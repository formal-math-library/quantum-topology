/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.JonesApproximation.CrossingGate

/-!
# A crossing of a braid as a gate on qubits

In the path model of Aharonov, Jones and Landau a crossing of a braid changes one vertex of a walk
on a line graph, with amplitudes that depend on this vertex and its two neighbours in the walk.  A
quantum computer that holds the vertices of the walk in qubits therefore performs the crossing by
one unitary gate on the qubits of three consecutive vertices.

The vertices are written as bit strings by a code `e`, an injective map from triples of vertices of
the line graph to the bit strings of the register.

## Main definitions

* `Published3.PathModel.encodedGenerator e`: the Temperley–Lieb generator on the register.
* `Published3.PathModel.crossingGate e`: the unitary gate of a crossing.
-/

namespace Published3

namespace PathModel

open JonesRep

variable {r : ℕ} {ι : Type*} [Fintype ι]

/-- The Temperley–Lieb generator of the path model on the qubits that hold three consecutive
vertices of a walk on the line graph with vertices `1, …, r - 1`, written as a bit string by the
code `e`.  It sends the code word of `(x, b, z)` to zero if `x ≠ z`, and the code word of
`(x, b, x)`, for a neighbour `b` of `x`, to the sum over the neighbours `b'` of `x` of the code
words of `(x, b', x)`, each multiplied by `√(λ_b λ_b') / λ_x`, where `λ_j = sin (π j / r)`.  The
code words of all other triples and the bit strings that are no code words go to zero.

See more: aharonov-jones-landau p.14
Convention: the register may hold the triple in any injective code; the source holds the first vertex in a counter and the next two steps in two bits. -/
noncomputable def encodedGenerator (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (1 : Matrix (ι → Bool) (ι → Bool) ℂ).submatrix id e * (bigTL r 2 0 le_rfl).map Complex.ofReal *
    (1 : Matrix (ι → Bool) (ι → Bool) ℂ).submatrix e id

/-- The generator on the register is Hermitian. -/
theorem star_encodedGenerator (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    star (encodedGenerator e) = encodedGenerator e := by
  rw [encodedGenerator, star_code]
  congr 2
  ext p q
  simp [Matrix.star_apply, bigTL_symm 0 le_rfl q p]

/-- The bit strings that stand for a walk: the code words of three consecutive vertices of a walk on
the line graph with vertices `1, …, r - 1`. -/
def walkWords (e : (Fin 3 → Fin r) ↪ (ι → Bool)) : Set (ι → Bool) :=
  e '' {a | (∀ j, (a j : ℕ) ≠ 0) ∧
    ∀ j : Fin 2, (a j.castSucc : ℕ) + 1 = a j.succ ∨ (a j.succ : ℕ) + 1 = a j.castSucc}

/-- The generator on the register vanishes on the bit strings that stand for no walk. -/
theorem encodedGenerator_of_notMem (e : (Fin 3 → Fin r) ↪ (ι → Bool)) (x : ι → Bool)
    {y : ι → Bool} (hy : y ∉ walkWords e) : encodedGenerator e x y = 0 := by
  rw [encodedGenerator, code_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Matrix.map_apply, bigTL_eq_zero fun hb => hy ⟨b, hb, h.2⟩, Complex.ofReal_zero]
  · rfl

variable [DecidableEq ι]

/-- The square of the generator on the register is `2 cos (π / r)` times the generator. -/
theorem encodedGenerator_mul_self (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    encodedGenerator e * encodedGenerator e =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • encodedGenerator e := by
  rw [encodedGenerator, code_mul_code, ← map_ofReal_mul, bigTL_mul_self, map_ofReal_smul,
    Matrix.mul_smul, Matrix.smul_mul]

open scoped Classical in
/-- The gate of a crossing of a braid in the path model, on the qubits that hold three consecutive
vertices of a walk in the code `e`.  The gate of an Artin generator is the unitary matrix that is
`A E + A⁻¹` on the bit strings that stand for a walk, where `E` is the Temperley–Lieb generator on
these qubits and `A = i e^{-πi/(2r)}`, and the identity on all other bit strings.  The gate of the
inverse of an Artin generator is its inverse, which is its adjoint.

See more: aharonov-jones-landau p.14
Convention: the register may hold the triple in any injective code; the source holds the first vertex in a counter and the next two steps in two bits. -/
noncomputable def crossingGate (e : (Fin 3 → Fin r) ↪ (ι → Bool)) :
    Matrix.unitaryGroup (ι → Bool) ℂ :=
  ⟨kauffmanA r • encodedGenerator e +
      Matrix.diagonal fun x => if x ∈ walkWords e then (kauffmanA r)⁻¹ else 1,
    crossing_mem_unitaryGroup (kauffmanA_ne_zero r) (star_kauffmanA r) (kauffmanA_sq_add_inv_sq r)
      (star_encodedGenerator e) (encodedGenerator_mul_self e) fun x _ =>
        encodedGenerator_of_notMem e x⟩

end PathModel

end Published3
