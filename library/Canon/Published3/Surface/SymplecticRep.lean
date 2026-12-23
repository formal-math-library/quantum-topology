/-
The action of the mapping classes of a bordered surface on its first homology.
-/
import Canon.Lemmas.GroupTheory.HeisenbergSeries
import Canon.Lemmas.Links3.Surface.BoundaryAut
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The symplectic representation

A mapping class of a surface of genus `g` with one boundary circle acts on the first homology
`ℤ^{2g}` of the surface and preserves the intersection form.  Here the mapping class is an
automorphism of the free group on `a_i`, `b_i` that fixes the boundary word, and the homology is the
abelianisation of the free group.

## Main definition

* `Published3.BoundaryAut.toSp g`: the symplectic representation.
-/

namespace Published3.BoundaryAut

variable {g : ℕ}

/-- The free generators `a_i` and `b_i`, numbered like the coordinates of the symplectic group. -/
def letter : Fin g ⊕ Fin g → Fin g × Fin 2 :=
  Sum.elim (fun i => (i, 0)) fun i => (i, 1)

/-- The class of a word in the abelianisation `ℤ^{2g}`: the exponent sums of the generators. -/
def exponents : FreeGroup (Fin g × Fin 2) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd fun p => if letter p = x then 1 else 0

/-- The matrix of the action of an automorphism on the abelianisation `ℤ^{2g}`: the entry `(p, q)`
is the exponent sum of the generator `p` in the image of the generator `q`. -/
def matrix (φ : MulAut (FreeGroup (Fin g × Fin 2))) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.of fun p q => (exponents (φ (.of (letter q)))).toAdd p

/-- Different numbers belong to different generators. -/
theorem letter_injective : Function.Injective (letter : Fin g ⊕ Fin g → Fin g × Fin 2) := by
  rintro (i | i) (j | j) h <;> simp_all [letter]

/-- The matrix acts on the classes of words as the automorphism does. -/
theorem matrix_mulVec (φ : MulAut (FreeGroup (Fin g × Fin 2))) (w : FreeGroup (Fin g × Fin 2)) :
    (matrix φ).mulVec (exponents w).toAdd = (exponents (φ w)).toAdd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    obtain ⟨q, rfl⟩ : ∃ q, letter q = x := by
      obtain ⟨i, j⟩ := x
      fin_cases j
      exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]
    ext p
    simp [exponents, matrix, Matrix.mulVec, dotProduct, letter_injective.eq_iff]
  | inv_of x h => simp [Matrix.mulVec_neg, h]
  | mul a b ha hb => simp [Matrix.mulVec_add, ha, hb]

/-- The matrix of a product is the product of the matrices. -/
theorem matrix_mul (φ ψ : MulAut (FreeGroup (Fin g × Fin 2))) :
    matrix (φ * ψ) = matrix φ * matrix ψ := by
  ext p q
  exact (congrFun (matrix_mulVec φ (ψ (.of (letter q)))) p).symm

/-- The matrix of the identity is the unit matrix. -/
theorem matrix_one : matrix (1 : MulAut (FreeGroup (Fin g × Fin 2))) = 1 := by
  ext p q
  simp [matrix, exponents, Matrix.one_apply, letter_injective.eq_iff]

open Group.LowerCentralGraded.Witnesses (Heisenberg)

/-- The image of the boundary word in the Heisenberg group. -/
theorem heisenberg_surfaceWord (f : FreeGroup (Fin g × Fin 2) →* Heisenberg) :
    f (.mk (FlatConnection.surfaceWord g)) = ⟨0, 0, ∑ i, ((f (.of (i, 0))).a * (f (.of (i, 1))).b -
      (f (.of (i, 1))).a * (f (.of (i, 0))).b)⟩ := by
  have h : ∀ l : List ℤ, (l.map fun c => (⟨0, 0, c⟩ : Heisenberg)).prod = ⟨0, 0, l.sum⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => simp [ih]
  rw [map_surfaceWord, ← List.sum_ofFn, ← h, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  ext <;> simp [commutatorElement_def]
  ring

/-- An automorphism that fixes the boundary word preserves the intersection form. -/
theorem matrix_mem_symplecticGroup (φ : BoundaryAut g) :
    matrix (φ : MulAut (FreeGroup (Fin g × Fin 2))) ∈ Matrix.symplecticGroup (Fin g) ℤ := by
  refine SymplecticGroup.mem_iff.2 (Matrix.ext fun p q => ?_)
  let f : FreeGroup (Fin g × Fin 2) →* Heisenberg :=
    FreeGroup.lift fun x => ⟨if letter p = x then 1 else 0, if letter q = x then 1 else 0, 0⟩
  have hf : ∀ w, (f w).a = (exponents w).toAdd p ∧ (f w).b = (exponents w).toAdd q := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x => simp [f, exponents]
    | inv_of x h => simp [h]
    | mul a b ha hb => simp [ha, hb]
  have hφ : φ.1 (.mk (FlatConnection.surfaceWord g)) = .mk (FlatConnection.surfaceWord g) := φ.2
  have h := congrArg Heisenberg.c (congrArg f hφ)
  rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.comp_apply, heisenberg_surfaceWord,
    heisenberg_surfaceWord] at h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (hf _).1, (hf _).2] at h
  have h1 : ∀ ψ : MulAut (FreeGroup (Fin g × Fin 2)),
      (matrix ψ * Matrix.J (Fin g) ℤ * (matrix ψ).transpose) p q =
        -∑ i, ((exponents (ψ (.of (i, 0)))).toAdd p * (exponents (ψ (.of (i, 1)))).toAdd q -
          (exponents (ψ (.of (i, 1)))).toAdd p * (exponents (ψ (.of (i, 0)))).toAdd q) := by
    intro ψ
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply, matrix, letter,
      apply_ite Neg.neg, mul_ite, Finset.sum_sub_distrib]
    ring
  have h2 := h1 1
  rw [matrix_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h2
  rw [h1, h2]
  exact congrArg Neg.neg h

/-- The *symplectic representation* of the mapping class group of the surface of genus `g` with one
boundary circle.  An automorphism of the free group on `a_i`, `b_i` that fixes the boundary word
acts on the abelianisation `ℤ^{2g}`, which is the first homology of the surface, and preserves the
intersection form.

See more: putman-johnson-homomorphism-its p.2
Convention: as a matrix, in the basis of the classes of the `a_i` and the `b_i`; the entry `(p, q)` is the exponent sum of the generator `p` in the image of the generator `q`. -/
def toSp (g : ℕ) : BoundaryAut g →* Matrix.symplecticGroup (Fin g) ℤ where
  toFun φ := ⟨matrix φ, matrix_mem_symplecticGroup φ⟩
  map_one' := Subtype.ext matrix_one
  map_mul' _ _ := Subtype.ext (matrix_mul _ _)

end Published3.BoundaryAut
