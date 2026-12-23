import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LocalWeights
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarSymbols

/-!
# The stellar identities of the `SO(3)` weights from the two elementary ones

When the weights of even colours, triangles and tetrahedra satisfy the identities of the two
elementary moves, the local sums of a new vertex in a tetrahedron, in a triangle and on an edge
take the values of the simplices that they subdivide.

## Main definitions

* `Canon.RobertsDouble.tetrahedronTerm`

## Main results

* `Canon.RobertsDouble.eta_mul_coneSum`, `Canon.RobertsDouble.eta_mul_faceSum`,
  `Canon.RobertsDouble.eta_mul_edgeSum`
-/

namespace Canon.RobertsDouble

open Finset

variable {r : ℕ} {q : ℂˣ}

open Classical in
/-- The tetrahedral coefficient of six colours, `0` unless its four triples are admissible. -/
noncomputable def tetrahedronTerm (r : ℕ) (q : ℂˣ) (a b c d e f : ℕ) : ℂ :=
  if IsAdmissibleSextuple r a b c d e f then tetrahedralCoefficient q a b c d e f else 0

/-- A six-tuple read from a symmetric table is admissible exactly when every triangle of it is. -/
theorem isAdmissibleSextuple_iff_forall {e : Fin 4 → Fin 4 → ℕ} (he : ∀ a b, e a b = e b a) :
    IsAdmissibleSextuple r (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) ↔
      ∀ a b c, a ≠ b → a ≠ c → b ≠ c → IsAdmissibleTriple r (e a b) (e a c) (e b c) := by
  refine ⟨fun h a b c hab hac hbc => ?_, fun h => ?_⟩
  · have h10 := he 1 0; have h20 := he 2 0; have h30 := he 3 0
    have h21 := he 2 1; have h31 := he 3 1; have h32 := he 3 2
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h ⊢
    revert hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
        false_implies, implies_true, h10, h20, h30, h21, h31, h32] <;> intros <;> omega
  · have h₁ := h 0 1 2 (by decide) (by decide) (by decide)
    have h₂ := h 0 2 3 (by decide) (by decide) (by decide)
    have h₃ := h 0 1 3 (by decide) (by decide) (by decide)
    have h₄ := h 1 2 3 (by decide) (by decide) (by decide)
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h₁ h₂ h₃ h₄ ⊢
    omega

open Classical in
/-- The term of a tetrahedron is symmetric in its vertices. -/
theorem tetrahedronTerm_perm {e : Fin 4 → Fin 4 → ℕ} (he : ∀ a b, e a b = e b a)
    (π : Equiv.Perm (Fin 4)) :
    tetrahedronTerm r q (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2)) (e (π 2) (π 3))
        (e (π 1) (π 3)) (e (π 0) (π 3)) =
      tetrahedronTerm r q (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) := by
  have h : IsAdmissibleSextuple r (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2)) (e (π 2) (π 3))
      (e (π 1) (π 3)) (e (π 0) (π 3)) ↔
      IsAdmissibleSextuple r (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) := by
    rw [isAdmissibleSextuple_iff_forall (e := fun a b => e (π a) (π b)) fun a b => he _ _,
      isAdmissibleSextuple_iff_forall he]
    refine ⟨fun h a b c hab hac hbc => ?_, fun h a b c hab hac hbc => h _ _ _
      (π.injective.ne hab) (π.injective.ne hac) (π.injective.ne hbc)⟩
    simpa using h (π.symm a) (π.symm b) (π.symm c) (π.symm.injective.ne hab)
      (π.symm.injective.ne hac) (π.symm.injective.ne hbc)
  simp only [tetrahedronTerm, h, tetrahedralCoefficient_perm q he π]

/-- The term of a tetrahedron is its coefficient when its four triangles are admissible. -/
theorem tetrahedronTerm_of_faces {a b c d e f : ℕ} (h₁ : IsAdmissibleTriple r a b c)
    (h₂ : IsAdmissibleTriple r f b d) (h₃ : IsAdmissibleTriple r e c d)
    (h₄ : IsAdmissibleTriple r a f e) :
    tetrahedronTerm r q a b c d e f = tetrahedralCoefficient q a b c d e f := by
  refine if_pos ?_
  simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h₁ h₂ h₃ h₄ ⊢
  omega

/-- Admissibility does not depend on the order of the first two colours. -/
theorem isAdmissibleTriple_swap {a b c : ℕ} (h : IsAdmissibleTriple r a b c) :
    IsAdmissibleTriple r b a c := by
  simp only [IsAdmissibleTriple, Nat.even_iff] at h ⊢
  omega

variable (r q) in
/-- The weights of even colours of the `SO(3)` sum as candidates for a move system. -/
abbrev HasMoveIdentities (K : ℂ) : Prop :=
  IsMoveSystem (fun a : Colour r => colorWeight q a.1)
    (fun a b c => triangleInv r q a.1 b.1 c.1)
    (fun a b c d e f => tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) K

variable {K η : ℂ}

open Classical in
/-- A new vertex in a tetrahedron. -/
theorem eta_mul_coneSum (H : HasMoveIdentities r q K) (hK : η * K = 1)
    (e : Fin 4 → Fin 4 → Colour r) (he : ∀ a b, e a b = e b a)
    (hadm : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      IsAdmissibleTriple r (e a b).1 (e a c).1 (e b c).1) :
    η * coneSum r q (fun a b => (e a b).1) = tetrahedronValue q fun a b => (e a b).1 := by
  let E : Colour r × Colour r × Colour r × Colour r ≃ (Fin 4 → Colour r) :=
    { toFun := fun z => ![z.1, z.2.1, z.2.2.1, z.2.2.2]
      invFun := fun x => (x 0, x 1, x 2, x 3)
      left_inv := fun z => by simp
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  have hsum : coneSum r q (fun a b => (e a b).1) =
      K * tetrahedronTerm r q (e 0 1).1 (e 0 2).1 (e 1 2).1 (e 2 3).1 (e 1 3).1 (e 0 3).1 := by
    rw [← H.tetrahedronVertex (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3), coneSum,
      ← E.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [H.t_swap23 (e 0 1) (e 0 3) (e 1 3), H.t_swap23 (e 0 2) (e 0 3) (e 2 3),
      H.t_swap12 (e 0 2), H.t_swap23 (e 1 2) (e 1 3) (e 2 3), H.t_swap12 (e 1 2) b,
      H.t_swap01 b (e 1 2)]
    simp only [Fin.prod_univ_four, tetrahedronValue, coneTable, Finset.prod_filter,
      E, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceLT, Fin.reduceEq, if_true, if_false, one_mul, mul_one]
    by_cases h01 : triangleInv r q (e 0 1).1 a.1 b.1 = 0
    · simp [h01]
    by_cases h02 : triangleInv r q (e 0 2).1 a.1 c.1 = 0
    · simp [h02]
    by_cases h03 : triangleInv r q (e 0 3).1 a.1 d.1 = 0
    · simp [h03]
    by_cases h12 : triangleInv r q (e 1 2).1 b.1 c.1 = 0
    · simp [h12]
    by_cases h13 : triangleInv r q (e 1 3).1 b.1 d.1 = 0
    · simp [h13]
    by_cases h23 : triangleInv r q (e 2 3).1 c.1 d.1 = 0
    · simp [h23]
    have A01 := isAdmissibleTriple_of_triangleInv_ne_zero h01
    have A02 := isAdmissibleTriple_of_triangleInv_ne_zero h02
    have A03 := isAdmissibleTriple_of_triangleInv_ne_zero h03
    have A12 := isAdmissibleTriple_of_triangleInv_ne_zero h12
    have A13 := isAdmissibleTriple_of_triangleInv_ne_zero h13
    have A23 := isAdmissibleTriple_of_triangleInv_ne_zero h23
    have B0 := hadm 1 2 3 (by decide) (by decide) (by decide)
    have B1 := hadm 0 2 3 (by decide) (by decide) (by decide)
    have B2 := hadm 0 1 3 (by decide) (by decide) (by decide)
    have B3 := hadm 0 1 2 (by decide) (by decide) (by decide)
    have hs : ∀ {u v w x y z : ℕ}, IsAdmissibleSextuple r u v w x y z →
        tetrahedronTerm r q u v w x y z = tetrahedralCoefficient q u v w x y z := fun h => if_pos h
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] 
      at A01 A02 A03 A12 A13 A23 B0 B1 B2 B3 hs
    rw [hs (by omega), hs (by omega), hs (by omega), hs (by omega)]
    ring
  rw [hsum, ← mul_assoc, hK, one_mul, tetrahedronValue, tetrahedronTerm, if_pos]
  exact (isAdmissibleSextuple_iff_forall fun a b => congrArg Subtype.val (he a b)).2 hadm

open Classical in
/-- A new vertex in the common triangle of two tetrahedra. -/
theorem eta_mul_faceSum (H : HasMoveIdentities r q K) (hK : η * K = 1)
    (c : Fin 3 → Fin 3 → Colour r) (x : Bool → Fin 3 → Colour r)
    (hadm : ∀ s, IsAdmissibleTriple r (c 0 1).1 (x s 0).1 (x s 1).1 ∧
      IsAdmissibleTriple r (c 0 2).1 (x s 0).1 (x s 2).1 ∧
      IsAdmissibleTriple r (c 1 2).1 (x s 1).1 (x s 2).1) :
    η * faceSum r q (fun u v => (c u v).1) (fun s v => (x s v).1) =
      triangleInv r q (c 0 1).1 (c 0 2).1 (c 1 2).1 *
        ∏ s, tetrahedralCoefficient q (c 0 1).1 (c 0 2).1 (c 1 2).1
          (x s 2).1 (x s 1).1 (x s 0).1 := by
  let E : Colour r × Colour r × Colour r ≃ (Fin 3 → Colour r) :=
    { toFun := fun z => ![z.1, z.2.1, z.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun z => by simp
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  let F : Colour r × Colour r ≃ (Bool → Colour r) :=
    { toFun := fun z b => cond b z.2 z.1
      invFun := fun x => (x false, x true)
      left_inv := fun z => by simp
      right_inv := fun x => by funext b; cases b <;> rfl }
  have hsum : faceSum r q (fun u v => (c u v).1) (fun s v => (x s v).1) =
      K * (tetrahedronTerm r q (c 0 1).1 (c 0 2).1 (c 1 2).1 (x false 2).1 (x false 1).1
          (x false 0).1 *
        tetrahedronTerm r q (c 0 1).1 (c 0 2).1 (c 1 2).1 (x true 2).1 (x true 1).1 (x true 0).1 *
        triangleInv r q (c 0 1).1 (c 0 2).1 (c 1 2).1) := by
    rw [← H.faceVertex (c 0 1) (c 0 2) (x false 0) (x true 0) (c 1 2) (x false 1) (x true 1)
      (x false 2) (x true 2), faceSum, ← E.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
    rw [← F.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [H.t_swap23 (c 0 1) (x false 0) (x false 1), H.t_swap23 (c 0 2) (x false 0) (x false 2),
      H.t_swap23 (c 1 2) (x false 1) (x false 2),
      H.t_swap23 (c 0 1) (x true 0) (x true 1), H.t_swap23 (c 0 2) (x true 0) (x true 2),
      H.t_swap23 (c 1 2) (x true 1) (x true 2)]
    simp only [Fin.prod_univ_three, Fintype.prod_bool, Finset.prod_filter, E, F, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cond_true, cond_false,
      Fin.reduceLT, if_true, if_false, one_mul, mul_one]
    by_cases h₁ : triangleInv r q (c 0 1).1 a.1 b.1 = 0
    · simp [h₁]
    by_cases h₂ : triangleInv r q (c 0 2).1 a.1 d.1 = 0
    · simp [h₂]
    by_cases h₃ : triangleInv r q (c 1 2).1 b.1 d.1 = 0
    · simp [h₃]
    by_cases h₄ : triangleInv r q (x false 0).1 a.1 u.1 = 0
    · simp [h₄]
    by_cases h₅ : triangleInv r q (x false 1).1 b.1 u.1 = 0
    · simp [h₅]
    by_cases h₆ : triangleInv r q (x false 2).1 d.1 u.1 = 0
    · simp [h₆]
    by_cases h₇ : triangleInv r q (x true 0).1 a.1 w.1 = 0
    · simp [h₇]
    by_cases h₈ : triangleInv r q (x true 1).1 b.1 w.1 = 0
    · simp [h₈]
    by_cases h₉ : triangleInv r q (x true 2).1 d.1 w.1 = 0
    · simp [h₉]
    have A₁ := isAdmissibleTriple_of_triangleInv_ne_zero h₁
    have A₂ := isAdmissibleTriple_of_triangleInv_ne_zero h₂
    have A₃ := isAdmissibleTriple_of_triangleInv_ne_zero h₃
    have A₄ := isAdmissibleTriple_of_triangleInv_ne_zero h₄
    have A₅ := isAdmissibleTriple_of_triangleInv_ne_zero h₅
    have A₆ := isAdmissibleTriple_of_triangleInv_ne_zero h₆
    have A₇ := isAdmissibleTriple_of_triangleInv_ne_zero h₇
    have A₈ := isAdmissibleTriple_of_triangleInv_ne_zero h₈
    have A₉ := isAdmissibleTriple_of_triangleInv_ne_zero h₉
    have Bf := hadm false
    have Bt := hadm true
    rw [tetrahedronTerm_of_faces A₁ A₄ A₅ Bf.1, tetrahedronTerm_of_faces A₂ A₄ A₆ Bf.2.1,
      tetrahedronTerm_of_faces A₃ A₅ A₆ Bf.2.2, tetrahedronTerm_of_faces A₁ A₇ A₈ Bt.1,
      tetrahedronTerm_of_faces A₂ A₇ A₉ Bt.2.1, tetrahedronTerm_of_faces A₃ A₈ A₉ Bt.2.2]
    ring
  rw [hsum, ← mul_assoc, hK, one_mul]
  by_cases hc : triangleInv r q (c 0 1).1 (c 0 2).1 (c 1 2).1 = 0
  · simp [hc]
  have A := isAdmissibleTriple_of_triangleInv_ne_zero hc
  have Bf := hadm false
  have Bt := hadm true
  rw [tetrahedronTerm_of_faces A (isAdmissibleTriple_swap Bf.2.1)
      (isAdmissibleTriple_swap Bf.2.2) Bf.1,
    tetrahedronTerm_of_faces A (isAdmissibleTriple_swap Bt.2.1)
      (isAdmissibleTriple_swap Bt.2.2) Bt.1, Fintype.prod_bool]
  ring

open Classical in
/-- A new vertex on an edge. -/
theorem eta_mul_edgeSum (H : HasMoveIdentities r q K) (hK : η * K = 1) {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (A B z : Fin N → Colour r)
    (hadm : ∀ i, IsAdmissibleTriple r (A i).1 (A (i + 1)).1 (z i).1 ∧
      IsAdmissibleTriple r (B i).1 (B (i + 1)).1 (z i).1) :
    η * edgeSum r q (fun i => (A i).1) (fun i => (B i).1) (fun i => (z i).1) =
      ringSum r q (fun i => (A i).1) (fun i => (B i).1) (fun i => (z i).1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hsum : edgeSum r q (fun i => (A i).1) (fun i => (B i).1) (fun i => (z i).1) =
      K * ringSum r q (fun i => (A i).1) (fun i => (B i).1) (fun i => (z i).1) := by
    rw [edgeSum, ringSum]
    refine Eq.trans (sum_congr rfl fun P _ => sum_congr rfl fun Q _ => sum_congr rfl fun y _ => ?_)
      (((H.edgeVertex A B z).symm).trans (congrArg (K * ·) (sum_congr rfl fun j _ => ?_)))
    · simp only [← prod_mul_distrib]
      refine congrArg _ ?_
      simp only [H.h_swap12 P (y _), H.h_swap12 Q (y _)]
      by_cases hz : ∃ i, triangleInv r q P.1 (A i).1 (y i).1 *
          triangleInv r q Q.1 (B i).1 (y i).1 * triangleInv r q (y i).1 (y (i + 1)).1 (z i).1 = 0
      · obtain ⟨i, hi⟩ := hz
        rw [prod_eq_zero (mem_univ i), prod_eq_zero (mem_univ i)] <;>
          rcases mul_eq_zero.1 hi with h | h <;> [rcases mul_eq_zero.1 h with h | h; skip;
            rcases mul_eq_zero.1 h with h | h; skip] <;> simp [h]
      · simp only [not_exists, mul_eq_zero, not_or] at hz
        refine prod_congr rfl fun i _ => ?_
        have a₁ := isAdmissibleTriple_of_triangleInv_ne_zero (hz i).1.1
        have a₂ := isAdmissibleTriple_of_triangleInv_ne_zero (hz i).1.2
        have a₃ := isAdmissibleTriple_of_triangleInv_ne_zero (hz i).2
        have b₁ := isAdmissibleTriple_of_triangleInv_ne_zero (hz (i + 1)).1.1
        have b₂ := isAdmissibleTriple_of_triangleInv_ne_zero (hz (i + 1)).1.2
        have c₁ := (hadm i).1
        have c₂ := (hadm i).2
        rw [tetrahedronTerm_of_faces a₁ (isAdmissibleTriple_swap c₁)
            (isAdmissibleTriple_swap a₃) b₁,
          tetrahedronTerm_of_faces a₂ (isAdmissibleTriple_swap c₂)
            (isAdmissibleTriple_swap a₃) b₂]
        ring
    · rw [← prod_mul_distrib]
      refine congrArg _ ?_
      by_cases hz : ∃ i, triangleInv r q j.1 (A i).1 (B i).1 = 0
      · obtain ⟨i, hi⟩ := hz
        rw [prod_eq_zero (mem_univ i), prod_eq_zero (mem_univ i)] <;> simp [hi]
      · simp only [not_exists] at hz
        refine prod_congr rfl fun i _ => ?_
        rw [tetrahedronTerm_of_faces (isAdmissibleTriple_of_triangleInv_ne_zero (hz i))
          (isAdmissibleTriple_swap (hadm i).1) (isAdmissibleTriple_swap (hadm i).2)
          (isAdmissibleTriple_of_triangleInv_ne_zero (hz (i + 1))), mul_comm]
  rw [hsum, ← mul_assoc, hK, one_mul]

end Canon.RobertsDouble
