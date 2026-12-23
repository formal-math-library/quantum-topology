import Canon.GukovManolescu.Plumbing
import Canon.Published2.TorusBundle.CyclicPlumbing
import Mathlib.NumberTheory.Modular

/-!
# Tests of the monodromy of a cyclic plumbing

The monodromy is unchanged, or conjugated, under the moves on plumbing graphs that do not change
the plumbed manifold: another vertex is the first one, a fibre is turned around, a vertex of Euler
number `±1` is blown down, a vertex of Euler number `0` is absorbed. Computed values: the cusp
singularities and the singular fibres of type `I_n` of elliptic surfaces. If all edges are negative,
the monodromy is a word in the standard generators of `SL(2, ℤ)`, with a continued fraction in its
first column.
-/

namespace Published2.TorusBundle.CyclicPlumbingSanity

open scoped MatrixGroups

/-- The monodromy of a path of vertices is the product of the monodromies of its parts. -/
theorem append (c d : List (ℤˣ × ℤ)) : cyclicPlumbingMonodromy (c ++ d) =
    cyclicPlumbingMonodromy c * cyclicPlumbingMonodromy d :=
  Subtype.ext ((congrArg List.prod List.map_append).trans List.prod_append)

/-- The monodromy does not depend, up to conjugation, on the first vertex. -/
theorem isConj_append_comm (c d : List (ℤˣ × ℤ)) :
    IsConj (cyclicPlumbingMonodromy (c ++ d)) (cyclicPlumbingMonodromy (d ++ c)) := by
  rw [append, append]
  exact isConj_iff.mpr ⟨(cyclicPlumbingMonodromy c)⁻¹, by group⟩

/-- The signs of the two edges at a vertex may be changed together. -/
theorem neg_neg (ε δ : ℤˣ) (a b : ℤ) (c : List (ℤˣ × ℤ)) :
    cyclicPlumbingMonodromy ((-ε, a) :: (-δ, b) :: c) =
      cyclicPlumbingMonodromy ((ε, a) :: (δ, b) :: c) := by
  refine Subtype.ext ?_
  simp only [cyclicPlumbingMonodromy, List.map_cons, List.prod_cons, Units.val_neg, neg_smul,
    neg_mul_neg, ← mul_assoc]

/-- A vertex of Euler number `-1` may be blown down. -/
theorem blowDown_neg_one (ε δ η : ℤˣ) (a b : ℤ) (c : List (ℤˣ × ℤ)) :
    cyclicPlumbingMonodromy ((ε, a) :: (δ, -1) :: (η, b) :: c) =
      cyclicPlumbingMonodromy ((ε * δ, a + 1) :: (η, b + 1) :: c) := by
  refine Subtype.ext ?_
  simp only [cyclicPlumbingMonodromy, List.map_cons, List.prod_cons, ← mul_assoc]
  congr 1
  simp only [smul_mul_smul_comm, Matrix.mul_fin_two, Units.val_mul]
  congrm _ • !![?_, ?_; ?_, ?_] <;> ring

/-- A vertex of Euler number `1` may be blown down, with a change of sign. -/
theorem blowDown_one (ε δ η : ℤˣ) (a b : ℤ) (c : List (ℤˣ × ℤ)) :
    cyclicPlumbingMonodromy ((ε, a) :: (δ, 1) :: (η, b) :: c) =
      cyclicPlumbingMonodromy ((-(ε * δ), a - 1) :: (η, b - 1) :: c) := by
  refine Subtype.ext ?_
  simp only [cyclicPlumbingMonodromy, List.map_cons, List.prod_cons, ← mul_assoc]
  congr 1
  simp only [smul_mul_smul_comm, Matrix.mul_fin_two, Units.val_mul, Units.val_neg, neg_mul,
    neg_smul, ← smul_neg, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty]
  congrm _ • !![?_, ?_; ?_, ?_] <;> ring

/-- A vertex of Euler number `0` may be absorbed: its neighbours become one vertex. -/
theorem absorb_zero (ε δ η : ℤˣ) (a b : ℤ) (c : List (ℤˣ × ℤ)) :
    cyclicPlumbingMonodromy ((ε, a) :: (δ, 0) :: (η, b) :: c) =
      cyclicPlumbingMonodromy ((-(ε * δ * η), a + b) :: c) := by
  refine Subtype.ext ?_
  simp only [cyclicPlumbingMonodromy, List.map_cons, List.prod_cons, ← mul_assoc]
  congr 1
  simp only [smul_mul_smul_comm, Matrix.mul_fin_two, Units.val_mul, Units.val_neg, neg_mul,
    neg_smul, ← smul_neg, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty]
  congrm _ • !![?_, ?_; ?_, ?_] <;> ring

/-- One vertex of Euler number `-3` gives the cusp singularity of trace `3`. -/
theorem cusp : (cyclicPlumbingMonodromy [(1, -3)]).1 = !![3, 1; -1, 0] := by
  simp [cyclicPlumbingMonodromy]

/-- A cycle of `n` vertices of Euler number `-2`, the singular fibre of type `I_n` of an elliptic
surface, has a unipotent monodromy, which is the `n`-th power of a Dehn twist. -/
theorem fibre (n : ℕ) : (cyclicPlumbingMonodromy (List.replicate n (1, -2))).1 =
    !![(n : ℤ) + 1, n; -n, 1 - n] := by
  induction n with
  | zero => simp [cyclicPlumbingMonodromy, Matrix.one_fin_two]
  | succ n ih =>
    rw [List.replicate_succ', append, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp only [cyclicPlumbingMonodromy, List.map_cons, List.map_nil, List.prod_singleton,
      Units.val_one, one_smul, Matrix.mul_fin_two, Nat.cast_succ]
    congrm !![?_, ?_; ?_, ?_] <;> ring

/-- If all edges are negative, the monodromy is a word in the generators `T` and `S`. -/
theorem eq_prod (a : List ℤ) : cyclicPlumbingMonodromy (a.map fun k ↦ (-1, k)) =
    (a.map fun k ↦ ModularGroup.T ^ k * ModularGroup.S).prod := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← List.singleton_append, append]
    congr 1
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S]
    simp [cyclicPlumbingMonodromy]

/-- The first column of this word is the continued fraction of the chain of the vertices. -/
theorem first_column (a : List ℤ) :
    ((cyclicPlumbingMonodromy (a.map fun k ↦ (-1, k))).1 0 0,
      (cyclicPlumbingMonodromy (a.map fun k ↦ (-1, k))).1 1 0) = Plumbing.chainPair a := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    rw [List.map_cons, ← List.singleton_append, append, Matrix.SpecialLinearGroup.coe_mul,
      Plumbing.chainPair, ← ih]
    simp [cyclicPlumbingMonodromy, Matrix.mul_apply, sub_eq_add_neg]

/-- If the signs of the edges alternate, the monodromy is a product of alternating upper and lower
transvections. -/
theorem eq_prod_transvection (l : List (ℤ × ℤ)) :
    (cyclicPlumbingMonodromy (l.flatMap fun p ↦ [(1, p.1), (-1, p.2)])).1 =
      (l.map fun p ↦ !![1, p.1; 0, 1] * !![1, 0; -p.2, 1]).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, append, Matrix.SpecialLinearGroup.coe_mul, ih, List.map_cons,
      List.prod_cons]
    congr 1
    simp [cyclicPlumbingMonodromy, add_comm]

end Published2.TorusBundle.CyclicPlumbingSanity
