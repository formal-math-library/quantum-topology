/-
Tests for the grading of the quantum matrix algebra.
-/
import Canon.Published2.QuantumMatrix.Degree
import Canon.Published2.QuantumMatrix.Hom
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Tests for the grading of the quantum matrix algebra

* The components are the powers of the span of the generators, and they make the quantum matrix
  algebra a graded algebra in the sense of Mathlib: it is their direct sum.
* Values: scalars have degree zero, generators degree one, the quantum determinant degree `n`.
* A generator does not have degree two.
-/

namespace Published2.QuantumMatrix.DegreeSanity

universe u

open QuantumGroup

open scoped DirectSum

variable (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ)

/-- Link. The component of degree `m` is the `m`-th power of the span of the generators, in
Mathlib's algebra of submodules. -/
theorem degree_eq_pow (m : ℕ) : degree R q n m =
    Submodule.span R (Set.range fun p : Fin n × Fin n => FRTBialgebra.gen _ p.1 p.2) ^ m := by
  rw [Submodule.span_pow, degree]
  refine congrArg _ (Set.ext fun a => Iff.trans ?_ Set.mem_pow.symm)
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun i => ⟨_, p i, rfl⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    choose p hp using fun i => (f i).2
    exact ⟨p, by simp only [← hp]⟩

/-- Value. A generator has degree one. -/
theorem gen_mem_degree (i j : Fin n) : FRTBialgebra.gen _ i j ∈ degree R q n 1 :=
  Submodule.subset_span ⟨fun _ => (i, j), by simp⟩

/-- Property. The scalars have degree zero, and degrees add in products. -/
theorem gradedMonoid_degree : SetLike.GradedMonoid (degree R q n) where
  one_mem := by rw [degree_eq_pow, pow_zero]; exact Submodule.one_le.1 le_rfl
  mul_mem a b x y hx hy := by
    rw [degree_eq_pow] at hx hy ⊢
    rw [pow_add]
    exact Submodule.mul_mem_mul hx hy

/-- Property. With these components the quantum matrix algebra is a graded algebra: it is their
direct sum. -/
theorem nonempty_gradedAlgebra : Nonempty (GradedAlgebra (degree R q n)) := by
  let := gradedMonoid_degree R q n
  let X : Matrix (Fin n) (Fin n) (⨁ m, degree R q n m) := fun i j =>
    DirectSum.of (fun m => degree R q n m) 1 ⟨_, gen_mem_degree R q n i j⟩
  let F := DirectSum.lof R ℕ (fun m => degree R q n m) (1 + 1)
  have hmul (i j k l : Fin n) : X i j * X k l = F ⟨FRTBialgebra.gen _ i j * FRTBialgebra.gen _ k l,
      SetLike.mul_mem_graded (gen_mem_degree R q n i j) (gen_mem_degree R q n k l)⟩ :=
    DirectSum.of_mul_of _ _
  have hg : IsQuantumMatrix q (FRTBialgebra.gen (glRMatrix q⁻¹ n)) :=
    isRTT_iff_isQuantumMatrix.1 (FRTBialgebra.isRTT_gen _)
  have hX : IsQuantumMatrix q X := {
    row := fun i k l h => by
      rw [hmul, hmul, ← map_smul]
      exact congrArg F (Subtype.ext (hg.row i h))
    column := fun k h => by
      rw [hmul, hmul, ← map_smul]
      exact congrArg F (Subtype.ext (hg.column k h))
    antidiagonal := fun h h' => by
      rw [hmul, hmul]
      exact congrArg F (Subtype.ext (hg.antidiagonal h h'))
    diagonal := fun h h' => by
      rw [hmul, hmul, hmul, ← map_smul]
      exact (map_sub F _ _).symm.trans (congrArg F (Subtype.ext (hg.diagonal h h'))) }
  have hgen (i j : Fin n) : lift X hX (FRTBialgebra.gen _ i j) = X i j :=
    FRTBialgebra.lift_gen _ _ i j
  have hprod : ∀ (m : ℕ) (p : Fin m → Fin n × Fin n),
      (List.ofFn fun a => X (p a).1 (p a).2).prod ∈
        LinearMap.range (DirectSum.lof R ℕ (fun m => degree R q n m) m) := by
    intro m
    induction m with
    | zero => exact fun p => ⟨1, by simp; rfl⟩
    | succ m ih =>
      intro p
      obtain ⟨y, hy⟩ := ih fun a => p a.succ
      have h : LinearMap.range (DirectSum.lof R ℕ (fun m => degree R q n m) (1 + m)) =
          LinearMap.range (DirectSum.lof R ℕ (fun m => degree R q n m) (m + 1)) := by
        rw [Nat.add_comm]
      rw [List.ofFn_succ, List.prod_cons, ← hy]
      exact h.le ⟨_, (DirectSum.of_mul_of _ _).symm⟩
  have hinv : (DirectSum.coeAlgHom (degree R q n)).comp (lift X hX) = AlgHom.id R _ :=
    FRTBialgebra.hom_ext fun i j => (congrArg _ (hgen i j)).trans (DirectSum.coeAlgHom_of _ _ _)
  refine ⟨GradedAlgebra.ofAlgHom _ (lift X hX) hinv fun m x => ?_⟩
  have hx : (x : OqM R q n) ∈ (LinearMap.range (DirectSum.lof R ℕ (fun m => degree R q n m)
      m)).comap (lift X hX).toLinearMap := by
    refine Submodule.span_le.2 ?_ x.2
    rintro _ ⟨p, rfl⟩
    have h := hprod m p
    simp only [← hgen] at h
    refine (Submodule.mem_comap.2 ?_)
    rwa [AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
  obtain ⟨y, hy⟩ := hx
  have hxy : (x : OqM R q n) = y := by
    exact (AlgHom.congr_fun hinv _).symm.trans ((congrArg (DirectSum.coeAlgHom (degree R q n))
      hy.symm).trans (DirectSum.coeAlgHom_of _ _ _))
  rw [Subtype.ext hxy]
  exact (congrArg (lift X hX) hxy.symm).trans hy.symm

/-- Value. The quantum determinant of `O_q(M_n)` has degree `n`. -/
theorem det_mem_degree : det R q n ∈ degree R q n n :=
  Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => (σ i, i), rfl⟩)

/-- A generator does not have degree two. -/
theorem gen_notMem_degree_two [Nontrivial R] (i : Fin n) :
    FRTBialgebra.gen _ i i ∉ degree R q n 2 := by
  intro h
  obtain ⟨_⟩ := nonempty_gradedAlgebra R q n
  have h1 := DirectSum.decompose_of_mem_same (degree R q n) (gen_mem_degree R q n i i)
  rw [DirectSum.decompose_of_mem_ne (degree R q n) h (by norm_num)] at h1
  have h2 := FRTBialgebra.counitHom_gen (glRMatrix q⁻¹ n) i i
  rw [← h1, map_zero, if_pos rfl] at h2
  exact zero_ne_one h2

end Published2.QuantumMatrix.DegreeSanity
