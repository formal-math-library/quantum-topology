import Canon.BraidRep.Basic
import Canon.Published.CompactQuantumGroup.ConcreteTensorCategory
import Canon.QuantumGroup.Corepresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Module
import Mathlib.Data.List.OfFn

/-!
# Tests of concrete tensor categories

The intertwiners between the tensor powers of a unitary matrix over a complex `*`-algebra are an
example.  For a unitary corepresentation of a compact matrix quantum group they are its intertwiners
in the category of finite-dimensional unitary corepresentations.  The upper triangular
and the symmetric matrices are no examples.
-/

namespace Published.CompactQuantumGroup.ConcreteTensorCategorySanity

open Matrix Kronecker

variable {n : ℕ} {A : Type*} [Ring A]

/-- The `k`-th tensor power of a square matrix over a ring: its entries are the products of `k`
entries. -/
def power (v : Matrix (Fin n) (Fin n) A) (k : ℕ) : Matrix (Fin k → Fin n) (Fin k → Fin n) A :=
  fun w w' => (List.ofFn fun i => v (w i) (w' i)).prod

theorem power_add (v : Matrix (Fin n) (Fin n) A) (k l : ℕ) :
    power v (k + l) =
      (power v k ⊗ₖ power v l).reindex (Fin.appendEquiv k l) (Fin.appendEquiv k l) := by
  ext a b
  obtain ⟨⟨a, a'⟩, rfl⟩ := (Fin.appendEquiv k l).surjective a
  obtain ⟨⟨b, b'⟩, rfl⟩ := (Fin.appendEquiv k l).surjective b
  have h : (fun i => v (Fin.append a a' i) (Fin.append b b' i)) =
      Fin.append (fun i => v (a i) (b i)) fun i => v (a' i) (b' i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (List.ofFn fun i => v (Fin.append a a' i) (Fin.append b b' i)).prod = _
  rw [h, List.ofFn_fin_append, List.prod_append]
  rfl

theorem kronecker_mem_unitary [StarRing A] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {P : Matrix ι ι A} {Q : Matrix κ κ A} (hP : P ∈ unitary (Matrix ι ι A))
    (hQ : Q ∈ unitary (Matrix κ κ A)) : P ⊗ₖ Q ∈ unitary (Matrix (ι × κ) (ι × κ) A) := by
  obtain ⟨hP1, hP2⟩ := Unitary.mem_iff.1 hP
  obtain ⟨hQ1, hQ2⟩ := Unitary.mem_iff.1 hQ
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · ext ⟨a, a'⟩ ⟨b, b'⟩
    calc (star (P ⊗ₖ Q) * P ⊗ₖ Q) (a, a') (b, b')
        = ∑ c', star (Q c' a') * (star P * P) a b * Q c' b' := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by
            simp [Matrix.star_apply, mul_assoc]
      _ = (1 : Matrix (ι × κ) (ι × κ) A) (a, a') (b, b') := by
          have h := congrFun (congrFun hQ1 a') b'
          rw [Matrix.mul_apply] at h
          rw [hP1]
          by_cases hab : a = b
          · simpa [hab, Matrix.one_apply] using h
          · simp [hab]
  · ext ⟨a, a'⟩ ⟨b, b'⟩
    calc (P ⊗ₖ Q * star (P ⊗ₖ Q)) (a, a') (b, b')
        = ∑ c, P a c * (Q * star Q) a' b' * star (P b c) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c' _ => by
            simp [Matrix.star_apply, mul_assoc]
      _ = (1 : Matrix (ι × κ) (ι × κ) A) (a, a') (b, b') := by
          have h := congrFun (congrFun hP2 a) b
          rw [Matrix.mul_apply] at h
          rw [hQ2]
          by_cases hab : a' = b'
          · simpa [hab, Matrix.one_apply] using h
          · simp [hab]

theorem reindex_mem_unitary [StarRing A] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {P : Matrix ι ι A} (hP : P ∈ unitary (Matrix ι ι A)) :
    P.reindex e e ∈ unitary (Matrix κ κ A) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hP
  rw [star_eq_conjTranspose] at h1 h2
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    rw [star_eq_conjTranspose, conjTranspose_reindex, reindex_apply, reindex_apply,
      submatrix_mul_equiv]
  · rw [h1, submatrix_one_equiv]
  · rw [h2, submatrix_one_equiv]

theorem power_mem_unitary [StarRing A] {v : Matrix (Fin n) (Fin n) A}
    (hv : v ∈ unitary (Matrix (Fin n) (Fin n) A)) (k : ℕ) :
    power v k ∈ unitary (Matrix (Fin k → Fin n) (Fin k → Fin n) A) := by
  induction k with
  | zero =>
    convert one_mem (unitary (Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) A))
    ext a b
    rw [Subsingleton.elim a b, Matrix.one_apply_eq, power, List.ofFn_zero, List.prod_nil]
  | succ k ih =>
    have h1 : power v 1 = v.reindex (Equiv.funUnique (Fin 1) (Fin n)).symm
        (Equiv.funUnique (Fin 1) (Fin n)).symm := by
      ext a b
      simp [power]
    rw [power_add, h1]
    exact reindex_mem_unitary _ (kronecker_mem_unitary ih (reindex_mem_unitary _ hv))

/-- The mixed product rule, when the inner entries commute. -/
theorem kronecker_mul_kronecker {ι κ μ ι' κ' μ' : Type*} [Fintype κ] [Fintype κ']
    {S : Matrix ι κ A} {P : Matrix κ μ A} {T : Matrix ι' κ' A} {Q : Matrix κ' μ' A}
    (h : ∀ i j k l, Commute (T i j) (P k l)) : S ⊗ₖ T * P ⊗ₖ Q = (S * P) ⊗ₖ (T * Q) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [Matrix.mul_apply, kronecker_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [kronecker_apply, kronecker_apply, mul_assoc, ← mul_assoc (T a' c'), (h a' c' c b).eq,
    mul_assoc, mul_assoc]

/-- Example: the intertwiners between the tensor powers of a unitary matrix over a complex
`*`-algebra.  For the fundamental corepresentation of a compact matrix quantum group this is its
representation category. -/
def intertwiners [Algebra ℂ A] [StarRing A] [StarModule ℂ A] {v : Matrix (Fin n) (Fin n) A}
    (hv : v ∈ unitary (Matrix (Fin n) (Fin n) A)) : ConcreteTensorCategory n where
  hom k l :=
    { carrier := {T | T.map (algebraMap ℂ A) * power v k = power v l * T.map (algebraMap ℂ A)}
      zero_mem' := by simp
      add_mem' := fun {S T} hS hT => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Matrix.map_add _ (map_add (algebraMap ℂ A)), Matrix.add_mul, Matrix.mul_add, hS, hT]
      smul_mem' := fun c T hT => by
        simp only [Set.mem_ofPred_eq] at *
        have h : (c • T).map (algebraMap ℂ A) = c • T.map (algebraMap ℂ A) := by
          ext i j
          simp [Algebra.smul_def]
        rw [h, Matrix.smul_mul, Matrix.mul_smul, hT] }
  one_mem k := by simp
  mul_mem {k l m S T} hS hT := by
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at *
    rw [Matrix.map_mul, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hS, Matrix.mul_assoc]
  conjTranspose_mem {k l T} hT := by
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at *
    obtain ⟨-, h1⟩ := Unitary.mem_iff.1 (power_mem_unitary hv k)
    obtain ⟨h2, -⟩ := Unitary.mem_iff.1 (power_mem_unitary hv l)
    rw [star_eq_conjTranspose] at h1 h2
    have h3 : Tᴴ.map (algebraMap ℂ A) = (T.map (algebraMap ℂ A))ᴴ :=
      Matrix.conjTranspose_map _ fun c => algebraMap_star_comm c
    have h4 := congrArg conjTranspose hT
    rw [conjTranspose_mul, conjTranspose_mul, ← h3] at h4
    calc Tᴴ.map (algebraMap ℂ A) * power v l
        = power v k * ((power v k)ᴴ * Tᴴ.map (algebraMap ℂ A)) * power v l := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = power v k * Tᴴ.map (algebraMap ℂ A) := by
          rw [h4, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  tensor_mem {k l k' l' S T} hS hT := by
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at *
    have h : ((S ⊗ₖ T).reindex (Fin.appendEquiv l l') (Fin.appendEquiv k k')).map (algebraMap ℂ A) =
        (S.map (algebraMap ℂ A) ⊗ₖ T.map (algebraMap ℂ A)).reindex (Fin.appendEquiv l l')
          (Fin.appendEquiv k k') := by
      ext a b
      simp
    rw [h, power_add, power_add]
    simp only [reindex_apply]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, kronecker_mul_kronecker, hS, hT,
      ← kronecker_mul_kronecker]
    · exact fun i j k l => (Algebra.commutes _ _).symm
    · exact fun i j k l => Algebra.commutes _ _

/-- Every number is an operator on the zeroth tensor power, and a morphism. -/
theorem hom_zero_zero (C : ConcreteTensorCategory n) : C.hom 0 0 = ⊤ := by
  refine eq_top_iff.2 fun T _ => ?_
  have h : T = T ![] ![] • 1 := by
    ext a b
    rw [Subsingleton.elim a ![], Subsingleton.elim b ![], Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  rw [h]
  exact (C.hom 0 0).smul_mem _ (C.one_mem 0)

/-- If all operators on `ℂⁿ` are morphisms, so are all operators on its tensor powers. -/
theorem hom_eq_top (C : ConcreteTensorCategory n) (h : C.hom 1 1 = ⊤) : (k : ℕ) → C.hom k k = ⊤
  | 0 => hom_zero_zero C
  | k + 1 => by
    refine eq_top_iff.2 fun T _ => ?_
    rw [matrix_eq_sum_single T]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    obtain ⟨⟨a, a'⟩, rfl⟩ := (Fin.appendEquiv k 1).surjective a
    obtain ⟨⟨b, b'⟩, rfl⟩ := (Fin.appendEquiv k 1).surjective b
    generalize T _ _ = x
    have h1 : single a b x ∈ C.hom k k := hom_eq_top C h k ▸ Submodule.mem_top
    have h2 : single a' b' 1 ∈ C.hom 1 1 := h ▸ Submodule.mem_top
    convert C.tensor_mem h1 h2
    rw [single_kronecker_single, mul_one, reindex_apply, submatrix_single_equiv]
    rfl

/-- Non-example: the upper triangular matrices are not the morphisms from `ℂ²` to `ℂ²`, as their
adjoints are lower triangular. -/
theorem hom_one_one_ne_upperTriangular (C : ConcreteTensorCategory 2) :
    ¬∀ T, T ∈ C.hom 1 1 ↔ T ![1] ![0] = 0 := by
  intro h
  have h1 := C.conjTranspose_mem ((h (single ![0] ![1] 1)).2 (by simp [single]))
  rw [h] at h1
  simp at h1

/-- Non-example: the symmetric matrices are not the morphisms from `ℂ²` to `ℂ²`, as their products
need not be symmetric. -/
theorem hom_one_one_ne_symmetric (C : ConcreteTensorCategory 2) :
    ¬∀ T, T ∈ C.hom 1 1 ↔ T ![0] ![1] = T ![1] ![0] := by
  intro h
  have h1 := C.mul_mem ((h (single ![0] ![0] 1)).2 (by simp [single]))
    ((h (single ![0] ![1] 1 + single ![1] ![0] 1)).2 (by simp [single]))
  rw [h, Matrix.mul_add, single_mul_single_same,
    single_mul_single_of_ne (h := by simp)] at h1
  simp at h1

section Corepresentation

universe u

variable {m : ℕ} {G : CompactMatrixQuantumGroup.{u} m} (V : UnitaryCorep G)

/-- The numbering of the words of length `k` by the indices of the `k`-th tensor power. -/
noncomputable def wordEquiv : (k : ℕ) → (Fin k → Fin V.dim) ≃ Fin (BraidRep.tensorPow V k).dim
  | 0 => Equiv.ofUnique (Fin 0 → Fin V.dim) (Fin 1)
  | k + 1 => (Fin.consEquiv fun _ => Fin V.dim).symm.trans
      (((Equiv.refl _).prodCongr (wordEquiv k)).trans finProdFinEquiv)

theorem mat_tensorPow : (k : ℕ) →
    (BraidRep.tensorPow V k).mat = (power V.mat k).reindex (wordEquiv V k) (wordEquiv V k)
  | 0 => by
    ext a b
    obtain ⟨a, rfl⟩ := (wordEquiv V 0).surjective a
    obtain ⟨b, rfl⟩ := (wordEquiv V 0).surjective b
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Subsingleton.elim a b]
    exact (Matrix.one_apply_eq (α := G.carrier) (wordEquiv V 0 b)).trans
      (by rw [power, List.ofFn_zero, List.prod_nil])
  | k + 1 => by
    ext a b
    obtain ⟨a, rfl⟩ := (wordEquiv V (k + 1)).surjective a
    obtain ⟨b, rfl⟩ := (wordEquiv V (k + 1)).surjective b
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have h : (BraidRep.tensorPow V k).mat (wordEquiv V k (Fin.tail a))
        (wordEquiv V k (Fin.tail b)) = power V.mat k (Fin.tail a) (Fin.tail b) := by
      rw [mat_tensorPow k]
      simp
    refine (finKron_apply V.mat (BraidRep.tensorPow V k).mat (a 0) (wordEquiv V k (Fin.tail a))
      (b 0) (wordEquiv V k (Fin.tail b))).trans ?_
    rw [h, power, power, List.ofFn_succ, List.prod_cons]
    rfl

/-- The tensor powers of a unitary corepresentation, with the official intertwiners between them. -/
theorem mem_intertwiners_iff {k l : ℕ} {T : Matrix (Fin l → Fin V.dim) (Fin k → Fin V.dim) ℂ} :
    T ∈ (intertwiners V.mat_mem_unitary).hom k l ↔
      T.reindex (wordEquiv V l) (wordEquiv V k) ∈
        UnitaryCorep.intertwiners (BraidRep.tensorPow V k) (BraidRep.tensorPow V l) := by
  rw [UnitaryCorep.mem_intertwiners, mat_tensorPow, mat_tensorPow]
  have h : UnitaryCorep.scalarMat (G := G) (T.reindex (wordEquiv V l) (wordEquiv V k)) =
      (T.map (algebraMap ℂ G.carrier)).reindex (wordEquiv V l) (wordEquiv V k) := rfl
  rw [h]
  simp only [reindex_apply]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  exact ((reindex (wordEquiv V l) (wordEquiv V k)).injective.eq_iff).symm

end Corepresentation

end Published.CompactQuantumGroup.ConcreteTensorCategorySanity
