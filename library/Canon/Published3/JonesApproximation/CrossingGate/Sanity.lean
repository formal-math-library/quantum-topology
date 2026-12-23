/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.JonesApproximation.CrossingGate

/-!
# Tests for the gate of a crossing in the path model

* On the walks of the path model the two matrices have the entries of the official matrices
  `JonesRep.tl` and `JonesRep.braidMatrix`, for every code (`tl_apply`, `braidMatrix_apply`).
* Some values: the loop value at a walk that turns at the end of the graph (`encodedGenerator_end`),
  the amplitude of a turn from one side to the other (`encodedGenerator_flip`), the factor `-A³` of
  a curl (`crossingGate_end`).
* The generator vanishes on a walk that does not turn (`encodedGenerator_straight`), and the gate
  fixes the bit strings that stand for no walk (`crossingGate_of_notMem`).
-/

namespace Published3

namespace CrossingGateSanity

open JonesRep PathModel

variable {r n ℓ : ℕ} {ι : Type*} [Fintype ι]

/-- The three vertices of a walk after `i`, `i + 1` and `i + 2` steps. -/
def window (i : Fin (n - 1)) (p : Path r n ℓ) : Fin 3 → Fin r :=
  fun j => p.1 ⟨i + j, by omega⟩

/-- The generator of the path model changes the walk by the generator on three vertices. -/
theorem tl_apply (e : (Fin 3 → Fin r) ↪ (ι → Bool)) (i : Fin (n - 1)) (p q : Path r n ℓ)
    (h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) :
    (tl r n ℓ i p q : ℂ) = encodedGenerator e (e (window i p)) (e (window i q)) := by
  have hw : ∀ j : Fin (2 + 1), (j : ℕ) ≠ 0 + 1 → window i p j = window i q j :=
    fun j hj => h ⟨i + j, by omega⟩ (by simp; omega)
  rw [encodedGenerator, code_apply_apply, Matrix.map_apply, tl_apply_eq, bigTL_apply, bigTL_apply,
    if_pos h, if_pos hw]
  rfl

/-- The entry at two walks `(x, b, x)` and `(x, b', x)` that leave the vertex `x` and return. -/
theorem encodedGenerator_turn (e : (Fin 3 → Fin r) ↪ (ι → Bool)) {x b b' : Fin r}
    (hb : Adj b x) (hb' : Adj b' x) :
    encodedGenerator e (e ![x, b', x]) (e ![x, b, x]) =
      ((√(weight r b' * weight r b) / weight r x : ℝ) : ℂ) := by
  rw [encodedGenerator, code_apply_apply, Matrix.map_apply, bigTL_turn hb hb']

/-- **The end of the graph.**  A walk that turns at the end of the graph is multiplied by the loop
value `d = 2 cos (π / r)`. -/
theorem encodedGenerator_end (hr : 3 ≤ r) (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    encodedGenerator e (e ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩])
        (e ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]) =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  rw [encodedGenerator, code_apply_apply, Matrix.map_apply, bigTL_end hr]

/-- **The Ising case** `r = 4`: a turn to the left of the vertex `2` goes to a turn to the right
with amplitude `√2 / 2`. -/
theorem encodedGenerator_flip (e : (Fin 3 → Fin 4) ↪ (ι → Bool)) :
    encodedGenerator e (e ![2, 3, 2]) (e ![2, 1, 2]) = ((√2 / 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := weight_four_eq
  rw [encodedGenerator_turn e (b := 1) (b' := 3) (x := 2) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩]
  show ((√(weight 4 3 * weight 4 1) / weight 4 2 : ℝ) : ℂ) = _
  rw [h1, h2, h3, div_one, Real.sqrt_mul_self (by positivity)]

/-- A walk that does not return to its vertex goes to zero. -/
theorem encodedGenerator_straight (e : (Fin 3 → Fin r) ↪ (ι → Bool)) {a : Fin 3 → Fin r}
    (h : a 0 ≠ a 2) (x : ι → Bool) : encodedGenerator e x (e a) = 0 := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨b, rfl⟩ := hx
    have h0 : ∀ v w, kern r (a ⟨0, by omega⟩) v w (a ⟨0 + 2, by omega⟩) = 0 :=
      fun v w => kern_eq_zero_of_ne fun h' => h (Fin.ext h')
    rw [encodedGenerator, code_apply_apply, Matrix.map_apply, bigTL_apply, h0, ite_self,
      Complex.ofReal_zero]
  · exact code_apply_of_notMem_range e _ hx _

variable [DecidableEq ι]

/-- The entries of the gate in the column of a bit string that stands for a walk. -/
theorem crossingGate_apply (e : (Fin 3 → Fin r) ↪ (ι → Bool)) (x : ι → Bool) {y : ι → Bool}
    (hy : y ∈ walkWords e) :
    (crossingGate e : Matrix (ι → Bool) (ι → Bool) ℂ) x y =
      kauffmanA r * encodedGenerator e x y + if x = y then (kauffmanA r)⁻¹ else 0 := by
  simp only [crossingGate, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  congr 1
  by_cases h : x = y
  · rw [if_pos h, if_pos h, h, if_pos hy]
  · rw [if_neg h, if_neg h]

/-- **The other bit strings.**  The gate fixes every bit string that stands for no walk. -/
theorem crossingGate_of_notMem (e : (Fin 3 → Fin r) ↪ (ι → Bool)) (x : ι → Bool) {y : ι → Bool}
    (hy : y ∉ walkWords e) :
    (crossingGate e : Matrix (ι → Bool) (ι → Bool) ℂ) x y = if x = y then 1 else 0 := by
  simp only [crossingGate, Matrix.add_apply, Matrix.smul_apply, encodedGenerator_of_notMem e x hy,
    smul_zero, zero_add, Matrix.diagonal_apply]
  by_cases h : x = y
  · rw [if_pos h, if_pos h, h, if_neg hy]
  · rw [if_neg h, if_neg h]

/-- The matrix of an Artin generator changes the walk by the gate on three vertices. -/
theorem braidMatrix_apply (e : (Fin 3 → Fin r) ↪ (ι → Bool)) (i : Fin (n - 1)) (p q : Path r n ℓ)
    (h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) :
    braidMatrix r n ℓ i p q =
      (crossingGate e : Matrix (ι → Bool) (ι → Bool) ℂ) (e (window i p)) (e (window i q)) := by
  have hw : e (window i p) = e (window i q) ↔ p = q := by
    refine ⟨fun h' => Subtype.ext (funext fun j => ?_), fun h' => by rw [h']⟩
    by_cases hj : (j : ℕ) = i + 1
    · have := congrFun (e.injective h') 1
      rwa [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
    · exact h j hj
  have hq : e (window i q) ∈ walkWords e :=
    ⟨window i q, ⟨fun _ => q.val_ne_zero _, fun j => q.step (k := i + j) (by omega)⟩, rfl⟩
  rw [crossingGate_apply e _ hq, ← tl_apply e i p q h]
  simp [braidMatrix, Matrix.one_apply, hw]

/-- **A curl.**  The gate of an Artin generator multiplies a walk that turns at the end of the graph
by `-A³`, the factor of a curl in the Kauffman bracket. -/
theorem crossingGate_end (hr : 3 ≤ r) (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    (crossingGate e : Matrix (ι → Bool) (ι → Bool) ℂ)
        (e ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩])
        (e ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]) = -kauffmanA r ^ 3 := by
  have hA := kauffmanA_ne_zero r
  have hd := kauffmanA_sq_add_inv_sq r
  have hw : e ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] ∈ walkWords e :=
    ⟨_, ⟨fun j => by fin_cases j <;> simp, fun j => by fin_cases j <;> simp⟩, rfl⟩
  rw [crossingGate_apply e _ hw, encodedGenerator_end hr, if_pos rfl, ← neg_neg (((_ : ℝ) : ℂ)),
    ← hd]
  field_simp
  ring

/-- On the walks the gate of the inverse of an Artin generator is the adjoint `A⁻¹ E + A`. -/
theorem inv_crossingGate_apply (e : (Fin 3 → Fin r) ↪ (ι → Bool)) {x : ι → Bool}
    (hx : x ∈ walkWords e) (y : ι → Bool) :
    (((crossingGate e)⁻¹ : Matrix.unitaryGroup (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ) x y =
      (kauffmanA r)⁻¹ * encodedGenerator e x y + if x = y then kauffmanA r else 0 := by
  have h := congrFun (congrFun (star_encodedGenerator e) x) y
  rw [Matrix.star_apply] at h
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_apply, crossingGate_apply e y hx, star_add, star_mul,
    h, star_kauffmanA, mul_comm, apply_ite star, star_zero, star_inv₀, star_kauffmanA, inv_inv]
  simp only [eq_comm]

end CrossingGateSanity

end Published3
