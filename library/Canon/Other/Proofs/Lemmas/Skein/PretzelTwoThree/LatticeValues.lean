import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Lattice

/-!
# Recursions determine the values of the two lattices

A family of values that satisfies the recursions of the lattices of graph and meridian curves and
agrees with them at the base curves agrees with them everywhere: first beside outer cores, for a
curve alone, and then beside inner cores. Here `y ^ a * z ^ b` is `monomialPair R a b`.

## Main results

* `Canon.PretzelTwoThree.eq_mul_graphValue`, `Canon.PretzelTwoThree.eq_graphBeside`
* `Canon.PretzelTwoThree.eq_mul_meridianValue`, `Canon.PretzelTwoThree.eq_meridianBeside`
-/

noncomputable section

open Polynomial
open Canon.Polynomial

namespace Canon.PretzelTwoThree

/-- A property that passes from two consecutive integers to both neighbours holds everywhere once
it holds at two. -/
theorem forall_of_consecutive {p : ℤ → Prop} (k₀ : ℤ) (h₀ : p k₀) (h₁ : p (k₀ + 1))
    (hup : ∀ k, p (k - 1) → p k → p (k + 1)) (hdown : ∀ k, p (k + 1) → p k → p (k - 1)) (k : ℤ) :
    p k := by
  have hu : ∀ d : ℕ, p (k₀ + d) ∧ p (k₀ + d + 1) := fun d => by
    induction d with
    | zero => simpa using And.intro h₀ h₁
    | succ d ih =>
      push_cast
      rw [← add_assoc]
      exact ⟨ih.2, hup _ (by simpa using ih.1) ih.2⟩
  have hd : ∀ d : ℕ, p (k₀ - d) ∧ p (k₀ - d + 1) := fun d => by
    induction d with
    | zero => simpa using And.intro h₀ h₁
    | succ d ih =>
      push_cast
      rw [← sub_sub]
      exact ⟨hdown _ ih.2 ih.1, by simpa using ih.1⟩
  rcases le_total k₀ k with h | h
  · simpa [Int.toNat_of_nonneg (sub_nonneg.2 h)] using (hu (k - k₀).toNat).1
  · simpa [Int.toNat_of_nonneg (sub_nonneg.2 h)] using (hd (k₀ - k).toNat).1

variable {R : Type*} [CommRing R] {A : Rˣ} {x : R} {M : Type*} [AddCommGroup M] [Module R M]
  (θ : R[X][X] →ₗ[R] M)

theorem C_X_mul_monomialPair (a b : ℕ) :
    C X * monomialPair R a b = monomialPair R (a + 1) b := by
  rw [monomialPair, monomialPair, ← mul_assoc, ← map_mul, pow_succ']

theorem X_mul_monomialPair (a b : ℕ) :
    X * monomialPair R a b = monomialPair R a (b + 1) := by
  rw [monomialPair, monomialPair, mul_left_comm, pow_succ']

theorem monomialPair_zero : monomialPair R 0 0 = 1 := by simp [monomialPair]

theorem graphValue_succ_right (i j : ℤ) :
    X * graphValue A x i j =
      C (C (↑A⁻¹ : R)) * graphValue A x i (j + 1) + C (C (A : R)) * graphValue A x i (j - 1) := by
  have h := fun a b => latticeSeq_recursion (scalarUnit A) (X : R[X][X]) (fun _ => 0) a b j
  set p := fun a b => latticeSeq (scalarUnit A) (C X : R[X][X]) (fun _ => 0) a b i
  have hA : ((scalarUnit A : R[X][X]ˣ) : R[X][X]) = C (C (A : R)) ∧
      ((↑(scalarUnit A)⁻¹ : R[X][X])) = C (C (↑A⁻¹ : R)) := ⟨rfl, rfl⟩
  simp only [hA.1, hA.2, add_zero] at h
  simp only [graphValue]
  linear_combination
    (p 1 0 * loopValue A + p 0 1 * (C (C (-(A : R) ^ 3)) * C X)) * h 1 0 +
    (p 1 0 * (C (C (-(A : R) ^ 3)) * X) + p 0 1 * (C (C (-(A : R) ^ 4)) * (C X * X) +
      C (C (-(A : R) ^ 2 * x)))) * h 0 1

theorem graphBeside_X_mul_right (v : ℤ × ℤ) (f : R[X][X]) :
    graphBeside A x v (X * f) = (A : R) • graphBeside A x (v + (0, 1)) f +
      (↑A⁻¹ : R) • graphBeside A x (v + (0, -1)) f := by
  simp only [graphBeside, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  rw [show coreShift A X = AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (A : R) +
      AddMonoidAlgebra.single (0, -1) (↑A⁻¹ : R) by simp [coreShift],
    add_mul, map_add, graphPairing_single_mul, graphPairing_single_mul]

theorem graphBeside_one (v : ℤ × ℤ) : graphBeside A x v 1 = graphValue A x v.1 v.2 := by
  simp only [graphBeside, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    AddMonoidAlgebra.one_def, graphPairing_single, one_smul, add_zero]

private theorem smul_eq (c : R) (g : R[X][X]) : C (C c) * g = c • g := by
  rw [Algebra.smul_def]; rfl

/-- The values of graph curves beside outer cores are multiples of their values alone, once four
of them are and the recursions hold: `F i j a b` is the value of the curve `(i, j)` below `a`
cores `y` and `b` cores `z`. -/
theorem eq_mul_graphValue (F : ℤ → ℤ → ℕ → ℕ → M)
    (hy : ∀ i j a b, F i j (a + 1) b =
      (↑A⁻¹ : R) • F (i + 1) j a b + (A : R) • F (i - 1) j a b)
    (hz : ∀ i j a b, F i j a (b + 1) =
      (↑A⁻¹ : R) • F i (j + 1) a b + (A : R) • F i (j - 1) a b)
    (h00 : ∀ a b, F 0 0 a b = θ (monomialPair R a b * graphValue A x 0 0))
    (h10 : ∀ a b, F 1 0 a b = θ (monomialPair R a b * graphValue A x 1 0))
    (h01 : ∀ a b, F 0 1 a b = θ (monomialPair R a b * graphValue A x 0 1))
    (h11 : ∀ a b, F 1 1 a b = θ (monomialPair R a b * graphValue A x 1 1)) (i j : ℤ) (a b : ℕ) :
    F i j a b = θ (monomialPair R a b * graphValue A x i j) := by
  have ey : ∀ i j a b, θ (monomialPair R (a + 1) b * graphValue A x i j) =
      (↑A⁻¹ : R) • θ (monomialPair R a b * graphValue A x (i + 1) j) +
        (A : R) • θ (monomialPair R a b * graphValue A x (i - 1) j) := fun i j a b => by
    rw [← C_X_mul_monomialPair, mul_comm (C X : R[X][X]), mul_assoc, graphValue_succ, mul_add,
      ← map_smul, ← map_smul, ← map_add, smul_eq, smul_eq, mul_smul_comm, mul_smul_comm]
  have ez : ∀ i j a b, θ (monomialPair R a (b + 1) * graphValue A x i j) =
      (↑A⁻¹ : R) • θ (monomialPair R a b * graphValue A x i (j + 1)) +
        (A : R) • θ (monomialPair R a b * graphValue A x i (j - 1)) := fun i j a b => by
    rw [← X_mul_monomialPair, mul_comm X, mul_assoc, graphValue_succ_right, mul_add,
      ← map_smul, ← map_smul, ← map_add, smul_eq, smul_eq, mul_smul_comm, mul_smul_comm]
  have step : ∀ {u v w u' v' w' : M}, w = (↑A⁻¹ : R) • u + (A : R) • v →
      w' = (↑A⁻¹ : R) • u' + (A : R) • v' → w = w' → (v = v' → u = u') ∧ (u = u' → v = v') := by
    intro u v w u' v' w' e e' he
    rw [e, e'] at he
    refine ⟨fun hv => ?_, fun hu => ?_⟩
    · have := congrArg (fun t => (A : R) • t) (add_right_cancel (hv ▸ he))
      simpa [smul_smul] using this
    · have := congrArg (fun t => (↑A⁻¹ : R) • t) (add_left_cancel (hu ▸ he))
      simpa [smul_smul] using this
  have col : ∀ j, (∀ a b, F 0 j a b = θ (monomialPair R a b * graphValue A x 0 j)) →
      (∀ a b, F 1 j a b = θ (monomialPair R a b * graphValue A x 1 j)) →
      ∀ i a b, F i j a b = θ (monomialPair R a b * graphValue A x i j) := fun j h₀ h₁ i =>
    forall_of_consecutive (p := fun i => ∀ a b, F i j a b =
      θ (monomialPair R a b * graphValue A x i j)) 0 h₀ (by simpa using h₁)
      (fun k hm hk a b => (step (hy k j a b) (ey k j a b) (hk _ b)).1 (hm a b))
      (fun k hp hk a b => (step (hy k j a b) (ey k j a b) (hk _ b)).2 (hp a b)) i
  exact forall_of_consecutive (p := fun j => ∀ i a b, F i j a b =
    θ (monomialPair R a b * graphValue A x i j)) 0 (col 0 h00 h10)
    (by simpa using col 1 h01 h11)
    (fun k hm hk i a b => (step (hz i k a b) (ez i k a b) (hk i a _)).1 (hm i a b))
    (fun k hp hk i a b => (step (hz i k a b) (ez i k a b) (hk i a _)).2 (hp i a b)) j i a b

/-- The values of graph curves beside inner cores follow from their values alone: `G i j a b` is
the value of the curve `(i, j)` above `a` cores `y` and `b` cores `z`. -/
theorem eq_graphBeside (G : ℤ → ℤ → ℕ → ℕ → M)
    (hy : ∀ i j a b, G i j (a + 1) b =
      (A : R) • G (i + 1) j a b + (↑A⁻¹ : R) • G (i - 1) j a b)
    (hz : ∀ i j a b, G i j a (b + 1) =
      (A : R) • G i (j + 1) a b + (↑A⁻¹ : R) • G i (j - 1) a b)
    (h0 : ∀ i j, G i j 0 0 = θ (graphValue A x i j)) (i j : ℤ) (a b : ℕ) :
    G i j a b = θ (graphBeside A x (i, j) (monomialPair R a b)) := by
  induction a generalizing i j with
  | zero =>
    induction b generalizing i j with
    | zero => rw [h0, monomialPair_zero, graphBeside_one]
    | succ b ih =>
      rw [hz, ih, ih, ← X_mul_monomialPair, graphBeside_X_mul_right, map_add, map_smul, map_smul,
        Prod.mk_add_mk, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
  | succ a ih =>
    rw [hy, ih, ih, ← C_X_mul_monomialPair, graphBeside_X_mul, map_add, map_smul, map_smul,
      Prod.mk_add_mk, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]

/-- The values of meridian curves beside outer cores are multiples of their values alone, once
two of them are and the recursion holds: `F k a b` is the value of the curve `k` below `a` cores
`y` and `b` cores `z`. -/
theorem eq_mul_meridianValue (F : ℤ → ℕ → ℕ → M)
    (hz : ∀ k a b, F k a (b + 1) = (↑A⁻¹ : R) ^ 2 • F (k + 1) a b + (A : R) ^ 2 • F (k - 1) a b +
      θ (monomialPair R a b * pairValue x k))
    (h3 : ∀ a b, F (-3) a b = θ (monomialPair R a b * meridianValue A x (-3)))
    (h2 : ∀ a b, F (-2) a b = θ (monomialPair R a b * meridianValue A x (-2))) (k : ℤ) (a b : ℕ) :
    F k a b = θ (monomialPair R a b * meridianValue A x k) := by
  have e : ∀ k a b, θ (monomialPair R a (b + 1) * meridianValue A x k) =
      (↑A⁻¹ : R) ^ 2 • θ (monomialPair R a b * meridianValue A x (k + 1)) +
        (A : R) ^ 2 • θ (monomialPair R a b * meridianValue A x (k - 1)) +
          θ (monomialPair R a b * pairValue x k) := fun k a b => by
    have hu : C (C ((↑A⁻¹ : R) ^ 2)) * C (C ((A : R) ^ 2)) = (1 : R[X][X]) := by
      simp [← map_mul, ← mul_pow]
    rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← X_mul_monomialPair, ← smul_eq, ← smul_eq,
      meridianValue_succ]
    congr 1
    linear_combination (-monomialPair R a b * (X * meridianValue A x k -
      C (C ((A : R) ^ 2)) * meridianValue A x (k - 1) - pairValue x k)) * hu
  refine forall_of_consecutive (p := fun k => ∀ a b, F k a b =
    θ (monomialPair R a b * meridianValue A x k)) (-3) h3 (by simpa using h2)
    (fun k hm hk a b => ?_) (fun k hp hk a b => ?_) k a b <;>
    have he := hk a (b + 1) <;> rw [hz, e] at he <;> simp only [add_left_inj] at he
  · rw [hm a b, add_left_inj] at he
    have := congrArg (fun t => (A : R) ^ 2 • t) he
    simpa only [smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul] using this
  · rw [hp a b, add_right_inj] at he
    have := congrArg (fun t => (↑A⁻¹ : R) ^ 2 • t) he
    simpa only [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul] using this

/-- The values of meridian curves beside inner cores follow from their values beside cores `y`
alone: `G k a b` is the value of the curve `k` above `b` cores `z`, beside `a` cores `y`. -/
theorem eq_meridianBeside (G : ℤ → ℕ → ℕ → M)
    (hz : ∀ k a b, G k a (b + 1) = (A : R) ^ 2 • G (k + 1) a b + (↑A⁻¹ : R) ^ 2 • G (k - 1) a b +
      θ (monomialPair R a b * pairValue x k))
    (h0 : ∀ k a, G k a 0 = θ (monomialPair R a 0 * meridianValue A x k)) (k : ℤ) (a b : ℕ) :
    G k a b = θ (C (X ^ a) * meridianBeside A x k b) := by
  induction b generalizing k with
  | zero => rw [h0, monomialPair, pow_zero, mul_one]; rfl
  | succ b ih =>
    rw [hz, ih, ih, ← map_smul, ← map_smul, ← map_add, ← map_add, meridianBeside, ← smul_eq,
      ← smul_eq, monomialPair]
    congr 1
    ring

end Canon.PretzelTwoThree

end
