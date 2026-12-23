import Canon.LieSuper.Classical
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Canon.Published2.Orthosymplectic.Wedge
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the wedge endomorphism

The wedge is antisymmetric in the graded sense.  For an even supersymmetric form it adds the degrees
of its two vectors to that of its argument, and it preserves the form in the graded sense, so it
lies in the orthosymplectic Lie superalgebra; for the standard form on `k^(m|2n)` this is the
library's `LieSuperalgebraB.ospSubmodule`.  For the dot product of three-space the wedges are the
cross products with a fixed vector, and for a symplectic form the square of a vector gives twice a
transvection.
-/

namespace Published2.Orthosymplectic.WedgeTest

open Matrix LieSuperalgebraB

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The value of a wedge at a vector. -/
theorem wedge_apply (B : LinearMap.BilinForm k V) (i j : ZMod 2) (u v w : V) :
    wedge B i j u v w = B v w • u - ((-1 : k) ^ (i.val * j.val) * B u w) • v := by
  rw [mul_smul]
  rfl

/-- The sign of an exchange squares to one. -/
private theorem sign_mul_self (n : ℕ) : (-1 : k) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; simp

/-- The two elements of `ℤ/2`. -/
private theorem zmod_two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

/-- In `ℤ/2` one and one make zero. -/
private theorem one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- The wedge is antisymmetric in the graded sense: exchanging two odd vectors changes nothing, and
any other exchange changes the sign. -/
theorem wedge_swap (B : LinearMap.BilinForm k V) (i j : ZMod 2) (u v : V) :
    wedge B j i v u = -((-1 : k) ^ (i.val * j.val) • wedge B i j u v) := by
  ext w
  have h := sign_mul_self (k := k) (i.val * j.val)
  simp only [wedge_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_sub, smul_smul,
    mul_comm j.val]
  rw [← mul_assoc, h, one_mul]
  abel

/-- The even and supersymmetric bilinear forms on a super vector space. -/
def IsEvenSupersymmetric (S : SuperVectorSpace k V) (B : LinearMap.BilinForm k V) : Prop :=
  ∀ i j, ∀ u ∈ S.part i, ∀ v ∈ S.part j,
    (i ≠ j → B u v = 0) ∧ B u v = (-1 : k) ^ (i.val * j.val) * B v u

/-- For an even form the wedge of vectors of degrees `i` and `j` has degree `i + j`. -/
theorem wedge_mem_part {S : SuperVectorSpace k V} {B : LinearMap.BilinForm k V}
    (hB : IsEvenSupersymmetric S B) {i j a : ZMod 2} {u v w : V} (hu : u ∈ S.part i)
    (hv : v ∈ S.part j) (hw : w ∈ S.part a) : wedge B i j u v w ∈ S.part (i + j + a) := by
  have h3 := (hB i a u hu w hw).1
  have h4 := (hB j a v hv w hw).1
  rw [wedge_apply]
  obtain rfl | rfl := zmod_two i <;> obtain rfl | rfl := zmod_two j <;>
    obtain rfl | rfl := zmod_two a <;>
    simp_all [one_add_one, Submodule.sub_mem, Submodule.smul_mem]

/-- For an even supersymmetric form the wedge preserves the form in the graded sense:
`B (X w) w' + (-1)^(|X| |w|) B w (X w') = 0`. -/
theorem wedge_preserves {S : SuperVectorSpace k V} {B : LinearMap.BilinForm k V}
    (hB : IsEvenSupersymmetric S B) {i j a : ZMod 2} {u v w : V} (hu : u ∈ S.part i)
    (hv : v ∈ S.part j) (hw : w ∈ S.part a) (w' : V) :
    B (wedge B i j u v w) w' + (-1 : k) ^ ((i + j).val * a.val) * B w (wedge B i j u v w') = 0 := by
  have h1 := hB a i w hw u hu
  have h2 := hB a j w hw v hv
  have h3 := hB i a u hu w hw
  have h4 := hB j a v hv w hw
  simp only [wedge_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain rfl | rfl := zmod_two i <;> obtain rfl | rfl := zmod_two j <;>
    obtain rfl | rfl := zmod_two a <;>
    simp [one_add_one, ZMod.val_one] at h1 h2 h3 h4 ⊢ <;> grind

/-! ### Comparison with the library's orthosymplectic Lie superalgebra -/

section Standard

variable {m n : ℕ}

/-- The degrees of the basis vectors of `k^(m|2n)`. -/
private abbrev ε : Fin m ⊕ (Fin n ⊕ Fin n) → ZMod 2 := blockParity (Fin m) (Fin n ⊕ Fin n)

/-- The condition for a matrix to lie in the orthosymplectic Lie superalgebra. -/
private theorem mem_osp {X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) k} :
    X ∈ ospSubmodule k m n ↔ ∀ a b, (Xᵀ * ospForm k m n) a b +
      (-1 : k) ^ ((ε a + ε b).val * (ε a).val) * (ospForm k m n * X) a b = 0 :=
  Iff.rfl

/-- The matrix of the wedge of two basis vectors of `k^(m|2n)` with its standard form. -/
def standardWedge (k : Type*) [Field k] {m n : ℕ} (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) k :=
  LinearMap.toMatrix'
    (wedge (Matrix.toBilin' (ospForm k m n)) (ε a) (ε b) (Pi.single a 1) (Pi.single b 1))

/-- The entries of the wedge of two basis vectors. -/
private theorem standardWedge_apply (a b c d : Fin m ⊕ (Fin n ⊕ Fin n)) :
    standardWedge k a b c d = ospForm k m n b d * (if c = a then 1 else 0) -
      (-1 : k) ^ ((ε a).val * (ε b).val) * ospForm k m n a d * (if c = b then 1 else 0) := by
  rw [standardWedge, LinearMap.toMatrix'_apply, wedge_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.toBilin'_single, Pi.single_apply]

/-- The standard form is even and supersymmetric. -/
private theorem ospForm_symm (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    (ε a ≠ ε b → ospForm k m n a b = 0) ∧
      ospForm k m n a b = (-1 : k) ^ ((ε a).val * (ε b).val) * ospForm k m n b a := by
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [ospForm, blockParity, Matrix.J, Matrix.one_apply, ZMod.val_one, eq_comm] <;>
    split_ifs <;> simp

/-- The wedges of basis vectors lie in the orthosymplectic Lie superalgebra. -/
theorem standardWedge_mem (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    standardWedge k a b ∈ ospSubmodule k m n := by
  refine mem_osp.mpr fun p q => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, standardWedge_apply, sub_mul, mul_sub,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h1 := ospForm_symm (k := k) b p
  have h2 := ospForm_symm (k := k) a p
  have h3 := ospForm_symm (k := k) a q
  have h4 := ospForm_symm (k := k) b q
  generalize ε a = i at *
  generalize ε b = j at *
  generalize ε p = x at *
  generalize ε q = y at *
  obtain rfl | rfl := zmod_two i <;> obtain rfl | rfl := zmod_two j <;>
    obtain rfl | rfl := zmod_two x <;> obtain rfl | rfl := zmod_two y <;>
    simp [one_add_one, ZMod.val_one] at h1 h2 h3 h4 ⊢ <;> grind

/-- The square of the Gram matrix of the standard form is `1` on the even and `-1` on the odd part.
-/
private theorem ospForm_mul_self (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) k)
    (p q : Fin m ⊕ (Fin n ⊕ Fin n)) :
    (ospForm k m n * (ospForm k m n * X)) p q = (-1 : k) ^ (ε p).val * X p q := by
  have h : ospForm k m n * ospForm k m n = Matrix.diagonal fun a => (-1 : k) ^ (ε a).val := by
    rw [ospForm, Matrix.fromBlocks_multiply, Matrix.J_squared]
    ext (a | a) (b | b) <;>
      simp [blockParity, Matrix.diagonal_apply, Matrix.one_apply, ZMod.val_one]
    split_ifs <;> simp
  rw [← Matrix.mul_assoc, h, Matrix.diagonal_mul]

/-- Twice an element of the orthosymplectic Lie superalgebra is a sum of wedges. -/
private theorem two_smul_eq {X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) k}
    (hX : X ∈ ospSubmodule k m n) :
    (2 : k) • X = ∑ a, ∑ b, (X * (ospForm k m n)ᵀ) a b • standardWedge k a b := by
  have hG : (ospForm k m n)ᵀ * ospForm k m n = 1 := by
    simp [ospForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.J]
  ext p q
  have h1 : ∑ b, (X * (ospForm k m n)ᵀ) p b * ospForm k m n b q = X p q := by
    rw [← Matrix.mul_apply, Matrix.mul_assoc, hG, Matrix.mul_one]
  have h2 : ∑ a, (-1 : k) ^ ((ε a).val * (ε p).val) * ospForm k m n a q *
      (X * (ospForm k m n)ᵀ) a p = -X p q := by
    have h3 : ∀ a, (-1 : k) ^ ((ε a).val * (ε p).val) * ospForm k m n a q *
        (X * (ospForm k m n)ᵀ) a p = (-1 : k) ^ ((ε q).val * (ε p).val) *
          ((X * (ospForm k m n)ᵀ)ᵀ p a * ospForm k m n a q) := fun a => by
      by_cases h : ε a = ε q
      · rw [h, Matrix.transpose_apply]; ring
      · rw [(ospForm_symm a q).1 h]; ring
    have h4 : ∀ r, ospForm k m n p r * (Xᵀ * ospForm k m n) r q =
        -((-1 : k) ^ ((ε p + ε q).val * (ε p).val)) *
          (ospForm k m n p r * (ospForm k m n * X) r q) := fun r => by
      by_cases h : ε p = ε r
      · rw [h, eq_neg_of_add_eq_zero_left (mem_osp.mp hX r q)]; ring
      · rw [(ospForm_symm p r).1 h]; ring
    rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_apply,
      Finset.sum_congr rfl fun r _ => h4 r, ← Finset.mul_sum, ← Matrix.mul_apply, ospForm_mul_self]
    generalize ε p = x
    generalize ε q = y
    obtain rfl | rfl := zmod_two x <;> obtain rfl | rfl := zmod_two y <;>
      simp [one_add_one, ZMod.val_one]
  simp only [Matrix.sum_apply, Matrix.smul_apply, standardWedge_apply, smul_eq_mul, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if p = b then _ else _)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [h1, two_mul, sub_eq_add_neg, ← neg_eq_iff_eq_neg.mpr h2]
  exact congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _))

/-- The wedges of basis vectors span the orthosymplectic Lie superalgebra `osp(m|2n)`, in every
characteristic other than two. -/
theorem span_standardWedge (h : (2 : k) ≠ 0) :
    Submodule.span k (Set.range fun p : (Fin m ⊕ (Fin n ⊕ Fin n)) × (Fin m ⊕ (Fin n ⊕ Fin n)) =>
      standardWedge k p.1 p.2) = ospSubmodule k m n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun X hX => ?_
  · rintro _ ⟨p, rfl⟩
    exact standardWedge_mem p.1 p.2
  · rw [← inv_smul_smul₀ h X, two_smul_eq hX]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩))

end Standard

/-! ### Examples -/

/-- For the dot product of three-space the wedge of `u` and `v` is the cross product with the vector
`u × v`: the wedges are the infinitesimal rotations. -/
theorem wedge_dotProduct (u v w : Fin 3 → ℚ) :
    wedge (dotProductBilin ℚ ℚ) 0 0 u v w = crossProduct w (crossProduct u v) := by
  rw [wedge_apply]
  ext i
  fin_cases i <;> simp [cross_apply, dotProductBilin, dotProduct, Fin.sum_univ_three] <;> ring

/-- For a symplectic form, on odd vectors, the wedge of a vector with itself is twice a
transvection. -/
theorem wedge_self_odd (u w : Fin 2 → ℚ) :
    wedge (Matrix.toBilin' !![0, 1; -1, 0]) 1 1 u u w = (2 * (u 0 * w 1 - u 1 * w 0)) • u := by
  rw [wedge_apply]
  ext i
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two, ZMod.val_one]
  ring

end Published2.Orthosymplectic.WedgeTest
