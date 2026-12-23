/-
Tests for the sparse encoding of qubits in the path model.
-/
import Canon.Published3.JonesApproximation.PathModel
import Canon.Published3.JonesApproximation.SparseEncoding
import Mathlib.Tactic

/-!
# Tests for the sparse encoding of qubits
-/

namespace Published3

namespace SparseEncodingSanity

open PathModel Matrix

variable {r Q : ℕ}

/-- The walks of the two states of one qubit. -/
theorem qubitWalk_one :
    (qubitWalk le_rfl fun _ : Fin 1 => false).1 = ![1, 2, 1, 2, 1] ∧
      (qubitWalk le_rfl fun _ : Fin 1 => true).1 = ![1, 2, 3, 2, 1] := by
  decide

/-- The walk of the string `01` of two bits. -/
theorem qubitWalk_two : (qubitWalk le_rfl ![false, true]).1 = ![1, 2, 1, 2, 1, 2, 3, 2, 1] := by
  decide

/-- In the middle of its group the walk is at the vertex `3` if the bit is `true`, and at the vertex
`1` if it is `false`. -/
theorem vertex_middle (h : 4 ≤ r) (x : Fin Q → Bool) (i : Fin Q) :
    (qubitWalk h x).vertex (4 * i + 2) = if x i then 3 else 1 := by
  have h1 : 4 * (i : ℕ) + 2 < 4 * Q + 1 := by omega
  have h2 : (4 * (i : ℕ) + 2) % 2 ≠ 1 := by omega
  have h3 : (4 * (i : ℕ) + 2) % 4 = 2 := by omega
  have h4 : (⟨(4 * (i : ℕ) + 2) / 4, by omega⟩ : Fin Q) = i := Fin.ext (by simp only; omega)
  simp only [JonesRep.Path.vertex, h1, dif_pos, qubitWalk, h2, h3, if_false, h4]
  split_ifs <;> rfl

/-- Different strings of bits have different walks. -/
theorem qubitWalk_injective (h : 4 ≤ r) :
    Function.Injective (qubitWalk h : (Fin Q → Bool) → JonesRep.Path r (4 * Q) 1) := by
  intro x y e
  funext i
  have := vertex_middle h x i
  rw [e, vertex_middle] at this
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at this ⊢

/-- The walks of the two states of a qubit are all the closed walks of four steps from the vertex
`1`: four particles of spin `1/2` with total charge zero carry exactly one qubit. -/
theorem qubitWalk_surjective_one (h : 4 ≤ r) :
    Function.Surjective (qubitWalk h : (Fin 1 → Bool) → JonesRep.Path r (4 * 1) 1) := by
  rintro ⟨p, h0, h4, hp, hs⟩
  have s0 : (p 0 : ℕ) + 1 = p 1 ∨ (p 1 : ℕ) + 1 = p 0 := hs 0
  have s1 : (p 1 : ℕ) + 1 = p 2 ∨ (p 2 : ℕ) + 1 = p 1 := hs 1
  have s3 : (p 3 : ℕ) + 1 = p 4 ∨ (p 4 : ℕ) + 1 = p 3 := hs 3
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have e4 : (p 4 : ℕ) = 1 := h4
  refine ⟨fun _ => decide ((p 2 : ℕ) = 3), Subtype.ext (funext fun j => Fin.ext ?_)⟩
  change Fin 5 at j
  fin_cases j
  · simp [qubitWalk, h0]
  · simp [qubitWalk]
    omega
  · simp [qubitWalk]
    split_ifs <;> simp <;> omega
  · simp [qubitWalk]
    omega
  · simp [qubitWalk]
    omega

/-- The coefficient of the encoded state at the walk of a string of bits is that of the string. -/
theorem qubitEncoding_apply (h : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) (x : Fin Q → Bool) :
    qubitEncoding h Q v (qubitWalk h x) = v x := by
  simp only [qubitEncoding, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [Pi.single_eq_of_ne fun e => hy (qubitWalk_injective h e).symm, mul_zero]
  · simp

/-- An encoded state has no other walks. -/
theorem qubitEncoding_apply_of_notMem (h : 4 ≤ r) (v : (Fin Q → Bool) → ℂ)
    (p : JonesRep.Path r (4 * Q) 1) (hp : p ∉ Set.range (qubitWalk h)) :
    qubitEncoding h Q v p = 0 := by
  simp only [qubitEncoding, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Pi.single_eq_of_ne fun e => hp ⟨y, e.symm⟩, mul_zero]

/-- The encoding preserves inner products. -/
theorem qubitEncoding_dotProduct (h : 4 ≤ r) (v w : (Fin Q → Bool) → ℂ) :
    star (qubitEncoding h Q v) ⬝ᵥ qubitEncoding h Q w = star v ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (qubitWalk h))),
    Finset.sum_image fun x _ y _ e => qubitWalk_injective h e]
  · simp [qubitEncoding_apply]
  · intro p _ hp
    rw [qubitEncoding_apply_of_notMem h w p (by simpa using hp), mul_zero]

private theorem qubitEncoding_single (h : 4 ≤ r) (x : Fin Q → Bool) :
    qubitEncoding h Q (Pi.single x 1) = Pi.single (qubitWalk h x) 1 := by
  simp [qubitEncoding, Fintype.linearCombination_apply_single]

private theorem vertex_start (h : 4 ≤ r) (x : Fin Q → Bool) (i : Fin Q) :
    (qubitWalk h x).vertex (4 * i) = 1 ∧ (qubitWalk h x).vertex (4 * i + 1) = 2 := by
  have h1 : 4 * (i : ℕ) < 4 * Q + 1 := by omega
  have h1' : 4 * (i : ℕ) + 1 < 4 * Q + 1 := by omega
  have h2 : 4 * (i : ℕ) % 2 ≠ 1 := by omega
  have h2' : (4 * (i : ℕ) + 1) % 2 = 1 := by omega
  constructor
  · rw [JonesRep.Path.vertex, dif_pos h1]
    simp only [qubitWalk, h2, if_false]
    rw [dif_neg (by omega)]
  · rw [JonesRep.Path.vertex, dif_pos h1']
    simp only [qubitWalk, h2', if_true]

private theorem tl_qubitWalk (h : 4 ≤ r) (x : Fin Q → Bool) (i : Fin Q)
    (p : JonesRep.Path r (4 * Q) 1) :
    JonesRep.tl r (4 * Q) 1 ⟨4 * i, by omega⟩ p (qubitWalk h x) =
      if p = qubitWalk h x ∧ x i = false then 2 * Real.cos (Real.pi / r) else 0 := by
  obtain ⟨v0, v1⟩ := vertex_start h x i
  have v2 := vertex_middle h x i
  simp only [JonesRep.tl, v0, v1, v2]
  by_cases hx : x i = true
  · simp [hx]
  have hx' : x i = false := by simpa using hx
  simp only [hx', if_false, Bool.false_eq_true, and_true]
  have key : (∀ j : Fin (4 * Q + 1), (j : ℕ) ≠ 4 * i + 1 → p.1 j = (qubitWalk h x).1 j) ↔
      p = qubitWalk h x := by
    refine ⟨fun hj => Subtype.ext (funext fun j => ?_), fun e j _ => by rw [e]⟩
    by_cases hji : (j : ℕ) = 4 * i + 1
    · have hs := p.2.2.2.2 ⟨4 * i, by omega⟩
      have hp := p.2.2.2.1 j
      have hq := hj ⟨4 * i, by omega⟩ (by simp)
      have e1 : (⟨4 * (i : ℕ), by omega⟩ : Fin (4 * Q)).succ = j := Fin.ext hji.symm
      have e2 : (⟨4 * (i : ℕ), by omega⟩ : Fin (4 * Q)).castSucc = ⟨4 * i, by omega⟩ := rfl
      rw [e1, e2, hq] at hs
      have w0 := v0
      rw [JonesRep.Path.vertex, dif_pos (by omega)] at w0
      have w1 := v1
      rw [JonesRep.Path.vertex, dif_pos (by omega)] at w1
      have e3 : (⟨4 * (i : ℕ) + 1, by omega⟩ : Fin (4 * Q + 1)) = j := e1
      rw [e3] at w1
      exact Fin.ext (by omega)
    · exact hj j hji
  by_cases hp : p = qubitWalk h x
  · rw [if_pos (key.2 hp), if_pos hp, hp, v1]
    have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have w2 : 0 ≤ JonesRep.weight r 2 := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ hr]
      push_cast
      nlinarith [Real.pi_pos]
    have w1 : JonesRep.weight r 1 ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ hr]
      push_cast
      nlinarith [Real.pi_pos]
    rw [Real.sqrt_mul_self w2, div_eq_iff w1, JonesRep.weight, JonesRep.weight]
    have : Real.pi * (2 : ℕ) / r = 2 * (Real.pi * (1 : ℕ) / r) := by push_cast; ring
    rw [this, Real.sin_two_mul]
    push_cast
    rw [mul_one]
    ring
  · rw [if_neg fun hk => hp (key.1 hk), if_neg hp]

/-- The Temperley–Lieb generator of the first pair of the group of a qubit, which projects this pair
to charge zero up to the factor `2 cos (π/r)`, keeps the state `0` of the qubit and kills its state
`1`. -/
theorem tl_mulVec_qubitEncoding (h : 4 ≤ r) (x : Fin Q → Bool) (i : Fin Q) :
    (JonesRep.tl r (4 * Q) 1 ⟨4 * i, by omega⟩).map Complex.ofReal *ᵥ
        qubitEncoding h Q (Pi.single x 1) =
      (if x i then 0 else (2 * Real.cos (Real.pi / r) : ℝ) : ℂ) •
        qubitEncoding h Q (Pi.single x 1) := by
  rw [qubitEncoding_single, Matrix.mulVec_single_one]
  funext p
  simp only [Matrix.col_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, tl_qubitWalk]
  by_cases hp : p = qubitWalk h x
  · cases hx : x i <;> simp [hp]
  · rw [if_neg fun hk => hp hk.1, Pi.single_eq_of_ne hp]
    simp

end SparseEncodingSanity

end Published3
