import Canon.Lemmas.JonesDichotomy.GenericPath
import Canon.Lemmas.Links3.FaceModel.JonesModel
import Canon.Published3.TemperleyLieb.PathModel

/-!
# Tests for the path model of the Temperley–Lieb algebra

With the coefficients of Aharonov, Jones and Landau the matrices are those of their model at a root
of unity. With the weights of an arbitrary loop value they satisfy the relations of the
Temperley–Lieb algebra. For all coefficients they are the matrices of a face model on the line
graph. The matrices on three strands are written out.
-/

namespace Published3.TemperleyLieb.PathModelSanity

open PathModel Matrix

/-- The walk `1, 2, 1, 2`. -/
def low : JonesRep.Path 4 3 2 := ⟨![1, 2, 1, 2], by decide⟩

/-- The walk `1, 2, 3, 2`. -/
def high : JonesRep.Path 4 3 2 := ⟨![1, 2, 3, 2], by decide⟩

/-- On three strands the generator `E 0` fixes the part in which the first two steps return. -/
theorem first (cup cap : ℕ → ℕ → ℕ) :
    generator cup cap 4 3 2 0 low low = cup 1 2 * cap 1 2 ∧
      generator cup cap 4 3 2 0 low high = 0 ∧ generator cup cap 4 3 2 0 high low = 0 ∧
        generator cup cap 4 3 2 0 high high = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On three strands the generator `E 1` has four entries: the minimum belongs to the row and the
maximum to the column. -/
theorem second (cup cap : ℕ → ℕ → ℕ) :
    generator cup cap 4 3 2 1 low low = cup 2 1 * cap 2 1 ∧
      generator cup cap 4 3 2 1 low high = cup 2 1 * cap 2 3 ∧
        generator cup cap 4 3 2 1 high low = cup 2 3 * cap 2 1 ∧
          generator cup cap 4 3 2 1 high high = cup 2 3 * cap 2 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {r n ℓ : ℕ}

/-- The coefficients `√(λ_x / λ_z)` with `λ_j = sin (π j / r)` give the matrices of Aharonov, Jones
and Landau. -/
theorem generator_eq_tl (i : Fin (n - 1)) :
    generator (fun z x => √(JonesRep.weight r x / JonesRep.weight r z))
      (fun z y => √(JonesRep.weight r y / JonesRep.weight r z)) r n ℓ i = JonesRep.tl r n ℓ i := by
  ext p q
  have hw (w : JonesRep.Path r n ℓ) (j : ℕ) : 0 ≤ JonesRep.weight r (w.vertex j) := by
    refine JonesRep.weight_nonneg ?_
    unfold JonesRep.Path.vertex
    split
    · exact (w.1 _).isLt.le
    · exact Nat.zero_le r
  unfold generator JonesRep.tl
  refine if_congr Iff.rfl ?_ rfl
  rw [← Real.sqrt_mul (div_nonneg (hw _ _) (hw _ _)), div_mul_div_comm,
    Real.sqrt_div (mul_nonneg (hw _ _) (hw _ _)), Real.sqrt_mul_self (hw _ _)]

open FaceModel in
/-- For all coefficients the matrices are those of the face model on the line graph in which a face
has the weight `cup l u * cap l d` if its corners `l` and `r` on the left and on the right agree,
and zero otherwise. -/
theorem generator_eq_faceModel {K : Type*} [MulZeroClass K] (cup cap : ℕ → ℕ → K) (h1 : 1 < r)
    (hℓ : ℓ < r) (i : Fin (n - 1)) :
    FaceModel.generator (lineAdj r) (fun l d r u => if l = r then cup l u * cap l d else 0) n
        ⟨1, h1⟩ ⟨ℓ, hℓ⟩ i =
      (generator cup cap r n ℓ i).submatrix (walkOfPath h1 hℓ).symm (walkOfPath h1 hℓ).symm := by
  ext1 p q
  obtain ⟨p, rfl⟩ := (walkOfPath h1 hℓ).surjective p
  obtain ⟨q, rfl⟩ := (walkOfPath h1 hℓ).surjective q
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    FaceModel.generator, Matrix.of_apply, ← ite_and, PathModel.generator, q.vertex_eq (by omega),
    q.vertex_eq (by omega), q.vertex_eq (by omega), p.vertex_eq (by omega)]
  exact if_congr (and_congr Iff.rfl Fin.ext_iff) rfl rfl

section Generic

variable {K : Type*} [Field K] {δ : K}

/-- The weights `λ_0 = 0`, `λ_1 = 1`, `λ_(j+2) = δ λ_(j+1) - λ_j` give the model of the loop value
`δ`. -/
theorem generator_eq_generic (δ : K) (i : Fin (n - 1)) :
    generator (fun z x => JonesRep.Generic.weight δ x / JonesRep.Generic.weight δ z) 1 r n ℓ i =
      JonesRep.Generic.tl δ r n ℓ i := by
  ext p q
  unfold generator JonesRep.Generic.tl
  refine if_congr Iff.rfl ?_ rfl
  simp

/-- The matrices of this model satisfy the relations of the Temperley–Lieb algebra for the loop
value `δ`, as long as no weight of a vertex of the graph vanishes. -/
theorem relations (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → JonesRep.Generic.weight δ j ≠ 0) :
    let E : Fin (n - 1) → Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) K :=
      generator (fun z x => JonesRep.Generic.weight δ x / JonesRep.Generic.weight δ z) 1 r n ℓ
    (∀ i, E i * E i = δ • E i) ∧
      (∀ i j : Fin (n - 1), i.val + 1 = j ∨ j.val + 1 = i → E i * E j * E i = E i) ∧
        ∀ i j : Fin (n - 1), i.val + 2 ≤ j → E i * E j = E j * E i := by
  simp only [generator_eq_generic]
  refine ⟨JonesRep.Generic.tl_mul_self hr hw, fun i j h => ?_, fun i j h =>
    JonesRep.Generic.tl_comm_of_add_two_le h⟩
  rcases h with h | h
  · exact JonesRep.Generic.tl_mul_mul_self hw h.symm
  · exact JonesRep.Generic.tl_mul_mul_self' hw h.symm

end Generic

end Published3.TemperleyLieb.PathModelSanity
