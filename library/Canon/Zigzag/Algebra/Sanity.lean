import Canon.Zigzag.Algebra
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Tests for the zigzag algebra

The multiplication table of the basis, the dimension `4m - 2`, the dual numbers for one vertex,
the relations of the doubled chain at an interior vertex, the degrees of the basis, and the
multiplicativity of the degree.
-/

namespace ZigzagAlgebra.Sanity

universe u

open scoped DualNumber

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The idempotents are orthogonal. -/
theorem e_mul_e (i j : Fin m) :
    (e i * e j : ZigzagAlgebra k m) = if i = j then e i else 0 := by
  split <;> ext <;> simp [e, arrowAt, Pi.single_apply] <;> grind

/-- The idempotents sum to the unit. -/
theorem sum_e : (∑ i : Fin m, e i : ZigzagAlgebra k m) = 1 := by
  have h : ∀ s : Finset (Fin m), (∑ i ∈ s, e i : ZigzagAlgebra k m) =
      ⟨fun i => if i ∈ s then 1 else 0, 0, 0⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext <;> simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      ext <;> simp [e, Pi.single_apply]
      grind
  rw [h]
  ext <;> simp

/-- The arrow `(j | i)` goes from `i` to `j`. -/
theorem e_mul_path_mul_e (p : ZigzagArrow m) :
    (e p.1.1 * path p * e p.1.2 : ZigzagAlgebra k m) = path p := by
  ext <;> simp [e, path, arrowAt, Pi.single_apply]
  grind

/-- An idempotent of another vertex kills an arrow from the left. -/
theorem e_mul_path_of_ne (p : ZigzagArrow m) (i : Fin m) (h : i ≠ p.1.1) :
    (e i * path p : ZigzagAlgebra k m) = 0 := by
  ext <;> simp [e, path, arrowAt, Pi.single_apply]
  grind

/-- An idempotent of another vertex kills an arrow from the right. -/
theorem path_mul_e_of_ne (p : ZigzagArrow m) (i : Fin m) (h : i ≠ p.1.2) :
    (path p * e i : ZigzagAlgebra k m) = 0 := by
  ext <;> simp [e, path, arrowAt, Pi.single_apply]
  grind

/-- A loop lies at its vertex. -/
theorem e_mul_X_mul_e (i j : Fin m) :
    (e i * X j * e i : ZigzagAlgebra k m) = if i = j then X j else 0 := by
  split <;> ext <;> simp [e, X, arrowAt, Pi.single_apply] <;> grind

/-- An arrow times another is the loop when the second is the opposite of the first, and zero
otherwise. -/
theorem path_mul_path (p q : ZigzagArrow m) :
    (path p * path q : ZigzagAlgebra k m) =
      if p.1.2 = q.1.1 ∧ p.1.1 = q.1.2 then X p.1.1 else 0 := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨⟨c, d⟩, hq⟩ := q
  ext i
  · split <;> simp [path, X]
  · split <;> simp [path, X]
  · have hterm : ∀ j : Fin m, (path ⟨(a, b), hp⟩ : ZigzagAlgebra k m).arrowAt i j *
        (path ⟨(c, d), hq⟩ : ZigzagAlgebra k m).arrowAt j i =
        if (i = a ∧ j = b) ∧ (j = c ∧ i = d) then 1 else 0 := fun j => by
      simp only [path, arrowAt, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
      split_ifs <;> grind
    rw [mul_loop]
    simp only [hterm]
    by_cases h : b = c ∧ a = d
    · obtain ⟨rfl, rfl⟩ := h
      by_cases hi : i = a <;> simp [path, X, hi, Finset.sum_ite_eq']
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (by grind))]
      simp [path, if_neg h]

/-- A loop times an arrow is zero, on both sides. -/
theorem X_mul_path (i : Fin m) (p : ZigzagArrow m) :
    (X i * path p : ZigzagAlgebra k m) = 0 ∧ (path p * X i : ZigzagAlgebra k m) = 0 := by
  constructor <;> ext <;> simp [X, path, arrowAt]

/-- The product of two loops is zero. -/
theorem X_mul_X (i j : Fin m) : (X i * X j : ZigzagAlgebra k m) = 0 := by
  ext <;> simp [X, arrowAt]

/-- Paths of length three vanish. -/
theorem path_mul_path_mul_path (p q r : ZigzagArrow m) :
    (path p * path q * path r : ZigzagAlgebra k m) = 0 := by
  rw [path_mul_path]
  split
  · exact (X_mul_path _ r).1
  · exact zero_mul _

/-- At an interior vertex the two loops of length two agree: `(1|0|1) = (1|2|1) = X_1` for three
vertices. -/
theorem interior_loops_agree :
    (path ⟨(1, 0), Or.inr rfl⟩ * path ⟨(0, 1), Or.inl rfl⟩ : ZigzagAlgebra ℤ 3) = X 1 ∧
    (path ⟨(1, 2), Or.inl rfl⟩ * path ⟨(2, 1), Or.inr rfl⟩ : ZigzagAlgebra ℤ 3) = X 1 := by
  constructor <;> rw [path_mul_path] <;> simp

/-- A path of length two that does not close up vanishes, and a loop is not zero. -/
theorem open_path_eq_zero :
    (path ⟨(0, 1), Or.inl rfl⟩ * path ⟨(1, 2), Or.inl rfl⟩ : ZigzagAlgebra ℤ 3) = 0 ∧
      (X 0 : ZigzagAlgebra ℤ 3) ≠ 0 := by
  refine ⟨by rw [path_mul_path]; simp, fun h => ?_⟩
  simpa [X] using congrFun (congrArg ZigzagAlgebra.loop h) 0

/-- For two vertices the algebra is not commutative. -/
theorem not_commutative :
    (e 0 * path ⟨(0, 1), Or.inl rfl⟩ : ZigzagAlgebra ℤ 2) ≠ path ⟨(0, 1), Or.inl rfl⟩ * e 0 := by
  intro h
  simpa [e, path] using congrFun (congrArg ZigzagAlgebra.arrow h) ⟨(0, 1), Or.inl rfl⟩

/-- For one vertex the zigzag algebra is the algebra of dual numbers `k[X]/(X²)`. -/
theorem nonempty_algEquiv_dualNumber :
    Nonempty (ZigzagAlgebra k 1 ≃ₐ[k] k[ε]) := by
  have hempty : IsEmpty (ZigzagArrow 1) := ⟨fun ⟨⟨a, b⟩, h⟩ => by omega⟩
  refine ⟨AlgEquiv.ofLinearEquiv
    { toFun := fun a => TrivSqZeroExt.inl (a.idem 0) + TrivSqZeroExt.inr (a.loop 0)
      invFun := fun x => ⟨fun _ => x.fst, 0, fun _ => x.snd⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp
      left_inv := fun a => by
        ext p
        · simp [Subsingleton.elim p 0]
        · exact isEmptyElim p
        · simp [Subsingleton.elim p 0]
      right_inv := fun x => by ext <;> simp } ?_ fun a b => ?_⟩
  · ext <;> simp
  · ext <;> simp [arrowAt, mul_comm]

/-- The algebra has rank `4m - 2`: it is free with one basis vector for each idempotent, arrow
and loop, and there are `2(m - 1)` arrows. -/
theorem finrank_eq [Nontrivial k] (n : ℕ) :
    Module.finrank k (ZigzagAlgebra k (n + 1)) = 4 * n + 2 := by
  have hcard : Fintype.card (ZigzagArrow (n + 1)) = 2 * n := by
    let f : Fin n ⊕ Fin n → ZigzagArrow (n + 1) := fun x => x.elim
      (fun i => ⟨(i.castSucc, i.succ), Or.inl (by simp)⟩)
      (fun i => ⟨(i.succ, i.castSucc), Or.inr (by simp)⟩)
    have hf : Function.Bijective f := by
      constructor
      · rintro (i | i) (j | j) h <;>
          simp [f, Fin.ext_iff] at h ⊢ <;> omega
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
        rcases h with h | h <;> simp at h
        · exact ⟨Sum.inl ⟨a, by omega⟩, by simp [f]; omega⟩
        · exact ⟨Sum.inr ⟨b, by omega⟩, by simp [f]; omega⟩
    rw [← Fintype.card_of_bijective hf]
    simp [two_mul]
  rw [LinearEquiv.finrank_eq (equivProd.linearEquiv k), Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, hcard, Fintype.card_fin]
  omega

/-- Idempotents, arrows and loops are homogeneous of degrees 0, 1 and 2. -/
theorem basis_mem_grading (i : Fin m) (p : ZigzagArrow m) :
    (e i : ZigzagAlgebra k m) ∈ grading k m 0 ∧ (path p : ZigzagAlgebra k m) ∈ grading k m 1 ∧
      (X i : ZigzagAlgebra k m) ∈ grading k m 2 := by
  simp [mem_grading, e, path, X]

/-- Idempotents, arrows and loops have no other degree. -/
theorem basis_notMem_grading [Nontrivial k] (i : Fin m) (p : ZigzagArrow m) (n : ℤ) :
    (n ≠ 0 → (e i : ZigzagAlgebra k m) ∉ grading k m n) ∧
      (n ≠ 1 → (path p : ZigzagAlgebra k m) ∉ grading k m n) ∧
      (n ≠ 2 → (X i : ZigzagAlgebra k m) ∉ grading k m n) := by
  refine ⟨fun h hm => ?_, fun h hm => ?_, fun h hm => ?_⟩
  · simpa [e] using congrFun ((mem_grading.1 hm).1 h) i
  · simpa [path] using congrFun ((mem_grading.1 hm).2.1 h) p
  · simpa [X] using congrFun ((mem_grading.1 hm).2.2 h) i

/-- Nothing has a degree outside 0, 1, 2. -/
theorem grading_eq_bot (n : ℤ) (h : n < 0 ∨ 2 < n) : grading k m n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro a ha
  refine ZigzagAlgebra.ext ((mem_grading.1 ha).1 ?_) ((mem_grading.1 ha).2.1 ?_)
    ((mem_grading.1 ha).2.2 ?_) <;> omega

/-- The degree is multiplicative: a product of elements of degrees `i` and `j` has degree
`i + j`, and `1` has degree zero. -/
theorem mul_mem_grading {i j : ℤ} {a b : ZigzagAlgebra k m} (ha : a ∈ grading k m i)
    (hb : b ∈ grading k m j) :
    a * b ∈ grading k m (i + j) ∧ (1 : ZigzagAlgebra k m) ∈ grading k m 0 :=
  ⟨SetLike.GradedMonoid.toGradedMul.mul_mem ha hb,
    SetLike.GradedOne.one_mem (A := grading k m)⟩

/-- The algebra is the internal direct sum of its degrees. -/
theorem grading_isInternal : DirectSum.IsInternal (grading k m) :=
  isInternal_grading

/-- Every element is the sum of its parts of degree 0, 1, 2. -/
theorem component_sum (a : ZigzagAlgebra k m) :
    a = component 0 a + component 1 a + component 2 a := by
  ext <;> simp [component]

end ZigzagAlgebra.Sanity
