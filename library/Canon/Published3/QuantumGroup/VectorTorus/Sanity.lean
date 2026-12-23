import Canon.Published3.QuantumGroup.VectorTorus

/-!
# Tests for the torus on the vector representation

The weights of opposite basis vectors are opposite in the series with a form, the highest weight is
`ε 0`, and the operators `E i` of the official vector representation raise weights by the simple
roots.  So `K γ` satisfies `K γ E i = p ^ (γ, α i) E i K γ`, and at a simple root it is the matrix
of `K i` in the official vector representation.  For `so 3`, `sp 2` and `so 4` the matrices of the
last generator are computed.
-/

namespace Published3.VectorTorusSanity

open Matrix QuantumGroup

universe u

section Weights

/-- The entries of the matrix unit at a row and a column given by numbers. -/
theorem unitAt_apply {k : Type u} [Field k] (N x y : ℕ) (a b : Fin N) :
    (ClassicalSeries.unitAt N x y a b : k) = if (a : ℕ) = x ∧ (b : ℕ) = y then 1 else 0 := rfl

/-- Value. In the `l`-th coordinate the weight of the `a`-th basis vector is one if `l` is the place
of `a` counted from the end, minus one if it is the place of `a` and the series has a form, and zero
otherwise. -/
theorem vectorWeight_apply (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) (l : Fin n) :
    vectorWeight S n a l = (if (l : ℕ) = S.dim n - (a + 1) then 1 else 0) -
      (if S ≠ .A ∧ (l : ℕ) = a then 1 else 0) := by
  rw [← Fin.val_rev]
  rfl

/-- Property. The operator `E i` of the vector representation raises weights by the simple root: two
basis vectors between which it has an entry differ in weight by that root. -/
theorem vectorWeight_sub_of_vectorE {k : Type u} [Field k] (S : ClassicalSeries) {n : ℕ}
    (hn : S.minParam ≤ n) (t : kˣ) (i : Fin (S.rank n)) (a b : Fin (S.dim n))
    (h : S.vectorE n t i a b ≠ 0) :
    vectorWeight S n a - vectorWeight S n b = S.simpleRoot n i := by
  ext l
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hl := l.isLt
  rw [Pi.sub_apply, vectorWeight_apply, vectorWeight_apply, ClassicalSeries.simpleRoot.eq_def]
  rw [ClassicalSeries.vectorE.eq_def] at h
  dsimp only at h
  by_cases h1 : (i : ℕ) + 1 < n
  · simp only [h1, if_true] at h ⊢
    by_cases hS : S = .A
    · subst hS
      have h2 : (a : ℕ) = ClassicalSeries.A.dim n - 1 - i ∧
          (b : ℕ) = ClassicalSeries.A.dim n - 2 - i := by
        by_contra hc
        exact h (by simp only [if_true]; rw [unitAt_apply, if_neg hc])
      simp only [ne_eq, not_true_eq_false, false_and, if_false, sub_zero,
        ClassicalSeries.dim] at h2 ⊢
      split_ifs <;> omega
    · have h2 : (a : ℕ) = i + 1 ∧ (b : ℕ) = i ∨
          (a : ℕ) = S.dim n - 1 - i ∧ (b : ℕ) = S.dim n - 2 - i := by
        by_contra hc
        rw [not_or] at hc
        exact h (by
          simp only [hS, if_false]
          rw [Matrix.sub_apply, unitAt_apply, unitAt_apply, if_neg hc.1, if_neg hc.2, sub_zero])
      have hN : 2 * n ≤ S.dim n := by
        rcases S with _ | ⟨_ | _⟩ | _ <;> simp_all [ClassicalSeries.dim]
      simp only [ne_eq, hS, not_false_eq_true, true_and]
      split_ifs <;> omega
  · simp only [h1, if_false] at h ⊢
    rcases S with _ | ⟨_ | _⟩ | _
    · exact absurd hi (by simp only [ClassicalSeries.rank]; omega)
    · change (ClassicalSeries.unitAt (ClassicalSeries.D.dim n) n (n - 2) -
        ClassicalSeries.unitAt (ClassicalSeries.D.dim n) (n + 1) (n - 1) : Matrix _ _ k) a b ≠ 0
        at h
      have h2 : (a : ℕ) = n ∧ (b : ℕ) = n - 2 ∨ (a : ℕ) = n + 1 ∧ (b : ℕ) = n - 1 := by
        by_contra hc
        rw [not_or] at hc
        exact h (by
          rw [Matrix.sub_apply, unitAt_apply, unitAt_apply, if_neg hc.1, if_neg hc.2, sub_zero])
      simp only [ClassicalSeries.dim, ClassicalSeries.rank, ClassicalSeries.minParam] at hi ha hn ⊢
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split_ifs <;> omega
    · change (ClassicalSeries.unitAt (ClassicalSeries.B.dim n) n (n - 1) - (t : k) •
        ClassicalSeries.unitAt (ClassicalSeries.B.dim n) (n + 1) n : Matrix _ _ k) a b ≠ 0 at h
      have h2 : (a : ℕ) = n ∧ (b : ℕ) = n - 1 ∨ (a : ℕ) = n + 1 ∧ (b : ℕ) = n := by
        by_contra hc
        rw [not_or] at hc
        exact h (by
          rw [Matrix.sub_apply, Matrix.smul_apply, unitAt_apply, unitAt_apply, if_neg hc.1,
            if_neg hc.2, smul_zero, sub_zero])
      simp only [ClassicalSeries.dim, ClassicalSeries.rank] at hi ha ⊢
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split_ifs <;> omega
    · change (ClassicalSeries.unitAt (ClassicalSeries.C.dim n) n (n - 1) : Matrix _ _ k) a b ≠ 0
        at h
      have h2 : (a : ℕ) = n ∧ (b : ℕ) = n - 1 := by
        by_contra hc
        exact h (by rw [unitAt_apply, if_neg hc])
      simp only [ClassicalSeries.dim, ClassicalSeries.rank] at hi ha ⊢
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split_ifs <;> omega

/-- Property. In the series with a form opposite basis vectors have opposite weights. -/
theorem vectorWeight_rev {S : ClassicalSeries} (hS : S ≠ .A) (n : ℕ) (a : Fin (S.dim n)) :
    vectorWeight S n a.rev = -vectorWeight S n a := by
  ext l
  simp [vectorWeight, ClassicalSeries.vectorWeight, hS]

/-- Value. The last basis vector of the vector representation of `sl 3`, `so 5`, `sp 4` and `so 4`
has the highest weight `ε 0`. -/
theorem vectorWeight_last :
    vectorWeight .A 3 (2 : Fin 3) = ![1, 0, 0] ∧ vectorWeight .B 2 (4 : Fin 5) = ![1, 0] ∧
      vectorWeight .C 2 (3 : Fin 4) = ![1, 0] ∧ vectorWeight .D 2 (3 : Fin 4) = ![1, 0] := by
  decide

/-- Value. The weights of the five basis vectors for `so 5` are `-ε 0`, `-ε 1`, `0`, `ε 1`,
`ε 0`. -/
theorem vectorWeight_B_two :
    (fun a : Fin 5 => vectorWeight .B 2 a) = ![![-1, 0], ![0, -1], ![0, 0], ![0, 1], ![1, 0]] := by
  decide

end Weights

section Torus

variable {k : Type u} [Field k]

/-- Property. `K 0` acts as the identity. -/
theorem vectorTorus_zero (S : ClassicalSeries) (n : ℕ) (p : kˣ) : vectorTorus S n p 0 = 1 := by
  simp [vectorTorus]

/-- Property. `K (γ + δ)` acts as the product of `K γ` and `K δ`. -/
theorem vectorTorus_add (S : ClassicalSeries) (n : ℕ) (p : kˣ) (γ δ : Fin n → ℤ) :
    vectorTorus S n p (γ + δ) = vectorTorus S n p γ * vectorTorus S n p δ := by
  simp [vectorTorus, add_dotProduct, zpow_add]

/-- Property. `K γ E i = p ^ (γ, α i) E i K γ` in the vector representation. -/
theorem vectorTorus_mul_vectorE (S : ClassicalSeries) {n : ℕ} (hn : S.minParam ≤ n) (t p : kˣ)
    (γ : Fin n → ℤ) (i : Fin (S.rank n)) :
    vectorTorus S n p γ * S.vectorE n t i =
      ((p ^ (γ ⬝ᵥ S.simpleRoot n i) : kˣ) : k) • (S.vectorE n t i * vectorTorus S n p γ) := by
  ext a b
  rw [vectorTorus, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : S.vectorE n t i a b = 0
  · rw [h, mul_zero, zero_mul, mul_zero]
  · rw [← vectorWeight_sub_of_vectorE S hn t i a b h, dotProduct_sub, mul_left_comm,
      ← Units.val_mul, ← zpow_add, sub_add_cancel, mul_comm]

/-- Link. In the official vector representation the generator `K i` acts as the element of the torus
at the simple root. -/
theorem vectorTorus_simpleRoot (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) (hπ : S.IsVectorRepresentation n t π)
    (i : Fin (S.rank n)) :
    π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        ((RootDatum.rootLattice (S.cartanDatum n)).root i)) =
      vectorTorus S n (t ^ S.scale) (S.simpleRoot n i) := by
  rw [(hπ i).1, vectorTorus]
  congr 1
  ext a
  rw [ClassicalSeries.rootWeightPairing, zpow_mul, zpow_natCast]
  rfl

/-- Value. For `so 3` and the short root the entries are `p⁻¹`, `1`, `p`. -/
theorem vectorTorus_B_one (p : kˣ) :
    vectorTorus .B 1 p ![1] = diagonal (![((p⁻¹ : kˣ) : k), 1, p] : Fin 3 → k) := by
  have h : (fun a : Fin 3 => vectorWeight .B 1 a) = ![![-1], ![0], ![1]] := by decide
  rw [vectorTorus]
  congr 1
  ext a
  rw [show vectorWeight .B 1 a = (![![-1], ![0], ![1]] : Fin 3 → Fin 1 → ℤ) a from congrFun h a]
  change Fin 3 at a
  fin_cases a <;> simp

end Torus

end Published3.VectorTorusSanity
