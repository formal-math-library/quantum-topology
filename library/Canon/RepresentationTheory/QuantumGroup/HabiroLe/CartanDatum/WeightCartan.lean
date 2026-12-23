import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.QuasiRAction
import Mathlib.FieldTheory.RatFunc.Degree

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup.WeightCartan

open DrinfeldJimbo

section Scalars

variable {k : Type*} [Field k]

/-- `intDegree (v ^ n) = n` in `k(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem intDegree_X_pow (n : ℕ) : RatFunc.intDegree (RatFunc.X ^ n : RatFunc k) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih,
      RatFunc.intDegree_X]
    push_cast
    ring

/-- `v ^ a = v ^ b` in `k(v)` forces `a = b`: the eigenvalues `v ^ n` are distinct.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem ratParam_zpow_inj {a b : ℤ}
    (h : ((ratParam k ^ a : (RatFunc k)ˣ) : RatFunc k) =
      ((ratParam k ^ b : (RatFunc k)ˣ) : RatFunc k)) : a = b := by
  have hdeg : ∀ m : ℤ, RatFunc.intDegree ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) = m := by
    intro m
    rw [Units.val_zpow_eq_zpow_val]
    show RatFunc.intDegree (RatFunc.X ^ m : RatFunc k) = m
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, intDegree_X_pow]
    | negSucc n =>
      rw [zpow_negSucc, RatFunc.intDegree_inv, intDegree_X_pow]
      rfl
  have := congrArg RatFunc.intDegree h
  rwa [hdeg, hdeg] at this

end Scalars

section Exponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight `α_i` of `E_i`: the `i`-th column `(A j i)_j` of the matrix `A` (for `U_q(g)` of a
Cartan datum, the Gram matrix: `K_β E_i K_β⁻¹ = v^{β · α_i} E_i`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rootWeight (A : Matrix ι ι ℤ) (i : ι) : ι → ℤ := fun j => A j i

/-- The value `(w, w')` of the form on weights, `(w · adj(A) w') / det A` (integer division). For
`A` symmetric with `det A ≠ 0` it obeys the two shift rules of `cartanExponent_add_left` and
`cartanExponent_add_right`, which is all that the Cartan part uses; on a pair that is not
integral the division rounds (a floor for `det A > 0`) (the junk of the integer quotient), and
the rules still hold. At det A = 0 the value is 0; at det A < 0 the quotient rounds up.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def cartanExponent (A : Matrix ι ι ℤ) (w w' : ι → ℤ) : ℤ :=
  (w ⬝ᵥ (A.adjugate *ᵥ w')) / A.det

/-- The column `α_i` is `A` applied to the basis vector `e_i`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rootWeight_eq_mulVec (A : Matrix ι ι ℤ) (i : ι) :
    rootWeight A i = A *ᵥ Pi.single i 1 := by
  ext j
  simp [rootWeight, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `(w, w' + α_i) = (w, w') + w_i`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_right (A : Matrix ι ι ℤ) (hdet : A.det ≠ 0) (w w' : ι → ℤ) (i : ι) :
    cartanExponent A w (w' + rootWeight A i) = cartanExponent A w w' + w i := by
  have h2 : w ⬝ᵥ (A.adjugate *ᵥ rootWeight A i) = A.det * w i := by
    rw [rootWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [dotProduct, Matrix.mulVec, Matrix.one_apply, Pi.single_apply, mul_comm]
  have h : w ⬝ᵥ (A.adjugate *ᵥ (w' + rootWeight A i)) =
      w ⬝ᵥ (A.adjugate *ᵥ w') + A.det * w i := by
    rw [Matrix.mulVec_add, dotProduct_add, h2]
  rw [cartanExponent, cartanExponent, h, Int.add_mul_ediv_left _ _ hdet]

/-- `(w + α_i, w') = (w, w') + w'_i`, for a symmetric `A`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_left (A : Matrix ι ι ℤ) (hA : Aᵀ = A) (hdet : A.det ≠ 0)
    (w w' : ι → ℤ) (i : ι) :
    cartanExponent A (w + rootWeight A i) w' = cartanExponent A w w' + w' i := by
  have hsymm : A.adjugateᵀ = A.adjugate := by rw [Matrix.adjugate_transpose, hA]
  have h2 : rootWeight A i ⬝ᵥ (A.adjugate *ᵥ w') = A.det * w' i := by
    rw [rootWeight_eq_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← hsymm,
      Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.adjugate_mul]
    simp [dotProduct_single]
  have h : (w + rootWeight A i) ⬝ᵥ (A.adjugate *ᵥ w') =
      w ⬝ᵥ (A.adjugate *ᵥ w') + A.det * w' i := by
    rw [add_dotProduct, h2]
  rw [cartanExponent, cartanExponent, h, Int.add_mul_ediv_left _ _ hdet]

end Exponent

section Weights

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- A weight decomposition of a representation `ρ` of `U_q(g)` of a Cartan datum: projections
`π_w` onto the weight spaces, `w` running over a finite set `S ⊆ ℤ^I`, orthogonal and summing to
the identity, with `K_β` acting on the `w`-th piece by `v^{β · w}`. (A finite-dimensional
representation of type 1 has one; that is not proved here.)

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
structure IsWeightDecomposition (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (S : Finset (ι → ℤ)) (π : (ι → ℤ) → Module.End (RatFunc k) V) : Prop where
  /-- `Σ_{w ∈ S} π_w = 1`. -/
  sum_eq_one : ∑ w ∈ S, π w = 1
  /-- `π_w² = π_w`. -/
  mul_self (w : ι → ℤ) : w ∈ S → π w * π w = π w
  /-- `π_w π_{w'} = 0` for `w ≠ w'`. -/
  mul_of_ne (w w' : ι → ℤ) : w ∈ S → w' ∈ S → w ≠ w' → π w * π w' = 0
  /-- `ρ(K_β) π_w = v^{β · w} π_w`. -/
  K_mul (β w : ι → ℤ) : w ∈ S →
    ρ (K β) * π w = ((ratParam k ^ (β ⬝ᵥ w) : (RatFunc k)ˣ) : RatFunc k) • π w

variable {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

/-- `π_w ρ(K_β) = v^{β · w} π_w`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.mul_K (hπ : IsWeightDecomposition ρ S π) (β : ι → ℤ)
    {w : ι → ℤ} (hw : w ∈ S) :
    π w * ρ (K β) = ((ratParam k ^ (β ⬝ᵥ w) : (RatFunc k)ˣ) : RatFunc k) • π w := by
  calc π w * ρ (K β) = π w * ρ (K β) * ∑ w' ∈ S, π w' := by rw [hπ.sum_eq_one, mul_one]
    _ = ∑ w' ∈ S, ((ratParam k ^ (β ⬝ᵥ w') : (RatFunc k)ˣ) : RatFunc k) • (π w * π w') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [mul_assoc, hπ.K_mul β w' hw', mul_smul_comm]
    _ = ((ratParam k ^ (β ⬝ᵥ w) : (RatFunc k)ˣ) : RatFunc k) • π w := by
      rw [Finset.sum_eq_single w]
      · rw [hπ.mul_self w hw]
      · intro b hb hne
        rw [hπ.mul_of_ne w b hw hb (Ne.symm hne), smul_zero]
      · intro h
        exact absurd hw h

/-- `π_a ρ(K_β) π_w = v^{β · w} π_a π_w`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_K_proj (hπ : IsWeightDecomposition ρ S π) (β : ι → ℤ)
    (a : ι → ℤ) {w : ι → ℤ} (hw : w ∈ S) :
    π a * ρ (K β) * π w = ((ratParam k ^ (β ⬝ᵥ w) : (RatFunc k)ˣ) : RatFunc k) • (π a * π w) := by
  rw [mul_assoc, hπ.K_mul β w hw, mul_smul_comm]

/-- If `(c - c') X = 0` with `c ≠ c'` then `X = 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eq_zero_of_smul_eq {X : Module.End (RatFunc k) V} {c c' : RatFunc k} (hc : c ≠ c')
    (h : c • X = c' • X) : X = 0 := by
  have h' : (c - c') • X = 0 := by rw [sub_smul, h, sub_self]
  have hne : c - c' ≠ 0 := sub_ne_zero.2 hc
  calc X = (c - c')⁻¹ • ((c - c') • X) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by rw [h', smul_zero]

/-- `E_i` raises the weight by `α_i`: `π_a ρ(E_i) π_w = 0` unless `a = w + α_i`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_E_proj (hπ : IsWeightDecomposition ρ S π) {a w : ι → ℤ}
    (ha : a ∈ S) (hw : w ∈ S) (i : ι) (hne : a ≠ w + rootWeight (Matrix.of D.pairing) i) :
    π a * ρ (E i) * π w = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hKE : ρ (K (Pi.single j 1)) * ρ (E i) =
      ((ratParam k ^ ((Pi.single j 1 ᵥ* (Matrix.of D.pairing)) i) : (RatFunc k)ˣ) : RatFunc k) •
        (ρ (E i) * ρ (K (Pi.single j 1))) := by
    rw [← map_mul, HopfWitness.K_mul_E, map_smul, map_mul]
  refine eq_zero_of_smul_eq (c := ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k))
    (c' := ((ratParam k ^ ((Pi.single j 1 ᵥ* (Matrix.of D.pairing)) i + Pi.single j 1 ⬝ᵥ w) :
      (RatFunc k)ˣ) : RatFunc k)) ?_ ?_
  · intro h
    apply hj
    have e := ratParam_zpow_inj h
    simp only [single_dotProduct, one_mul, Pi.add_apply, rootWeight] at e ⊢
    rw [e]
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    ring
  · calc ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k) •
          (π a * ρ (E i) * π w)
        = π a * ρ (K (Pi.single j 1)) * ρ (E i) * π w := by
          rw [hπ.mul_K _ ha, smul_mul_assoc, smul_mul_assoc]
      _ = π a * (ρ (K (Pi.single j 1)) * ρ (E i)) * π w := by simp only [mul_assoc]
      _ = _ := by
          rw [hKE, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
            hπ.K_mul _ w hw, mul_smul_comm, mul_smul_comm, smul_smul, ← Units.val_mul,
            ← zpow_add]
          simp only [mul_assoc]

/-- `F_i` lowers the weight by `α_i`: `π_a ρ(F_i) π_w = 0` unless `a + α_i = w`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_F_proj (hπ : IsWeightDecomposition ρ S π) {a w : ι → ℤ}
    (ha : a ∈ S) (hw : w ∈ S) (i : ι) (hne : a + rootWeight (Matrix.of D.pairing) i ≠ w) :
    π a * ρ (F i) * π w = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hKF : ρ (K (Pi.single j 1)) * ρ (F i) =
      ((ratParam k ^ (-(Pi.single j 1 ᵥ* (Matrix.of D.pairing)) i) : (RatFunc k)ˣ) : RatFunc k) •
        (ρ (F i) * ρ (K (Pi.single j 1))) := by
    rw [← map_mul, HopfWitness.K_mul_F, map_smul, map_mul]
  refine eq_zero_of_smul_eq (c := ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k))
    (c' := ((ratParam k ^ (-(Pi.single j 1 ᵥ* (Matrix.of D.pairing)) i + Pi.single j 1 ⬝ᵥ w) :
      (RatFunc k)ˣ) : RatFunc k)) ?_ ?_
  · intro h
    apply hj
    have e := ratParam_zpow_inj h
    simp only [single_dotProduct, one_mul, Pi.add_apply, rootWeight] at e ⊢
    rw [e]
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  · calc ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k) •
          (π a * ρ (F i) * π w)
        = π a * ρ (K (Pi.single j 1)) * ρ (F i) * π w := by
          rw [hπ.mul_K _ ha, smul_mul_assoc, smul_mul_assoc]
      _ = π a * (ρ (K (Pi.single j 1)) * ρ (F i)) * π w := by simp only [mul_assoc]
      _ = _ := by
          rw [hKF, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
            hπ.K_mul _ w hw, mul_smul_comm, mul_smul_comm, smul_smul, ← Units.val_mul,
            ← zpow_add]
          simp only [mul_assoc]

end Weights

section CartanPart

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

omit [Fintype ι] [DecidableEq ι] in
/-- The Gram matrix of a Cartan datum is symmetric.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gram_transpose (D : _root_.CartanDatum ι) : (Matrix.of D.pairing)ᵀ = (Matrix.of D.pairing) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, _root_.CartanDatum.pairing]
  exact D.isSymm.eq _ _

/-- The Cartan part `Dm = Σ_{a, b ∈ S} v^{-(a, b)} π_a ⊗ π_b` on `V ⊗ V`: the scalar
`v^{-(λ, λ')}` on `V_λ ⊗ V_λ'`, with `(λ, λ') = cartanExponent A λ λ'`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def cartanPart (A : Matrix ι ι ℤ) (S : Finset (ι → ℤ))
    (π : (ι → ℤ) → Module.End (RatFunc k) V) : Module.End (RatFunc k) (V ⊗[RatFunc k] V) :=
  ∑ a ∈ S, ∑ b ∈ S, ((ratParam k ^ (-cartanExponent A a b) : (RatFunc k)ˣ) : RatFunc k) •
    TensorProduct.map (π a) (π b)

/-- `map (Σ f) g = Σ map f g`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem map_sum_left {α : Type*} (s : Finset α) (f : α → Module.End (RatFunc k) V)
    (g : Module.End (RatFunc k) V) :
    TensorProduct.map (∑ a ∈ s, f a) g = ∑ a ∈ s, TensorProduct.map (f a) g := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [TensorProduct.map_zero_left]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, TensorProduct.map_add_left, ih]

/-- `map g (Σ f) = Σ map g f`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem map_sum_right {α : Type*} (s : Finset α) (f : α → Module.End (RatFunc k) V)
    (g : Module.End (RatFunc k) V) :
    TensorProduct.map g (∑ a ∈ s, f a) = ∑ a ∈ s, TensorProduct.map g (f a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [TensorProduct.map_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, TensorProduct.map_add_right, ih]

variable {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

/-- `Σ_{a, b} π_a ⊗ π_b = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.sum_map_eq_one (hπ : IsWeightDecomposition ρ S π) :
    ∑ a ∈ S, ∑ b ∈ S, TensorProduct.map (π a) (π b) = 1 := by
  simp only [← map_sum_right, ← map_sum_left, hπ.sum_eq_one, TensorProduct.map_one]

/-- Two operators on `V ⊗ V` with the same blocks `(π_a ⊗ π_b) Z (π_a' ⊗ π_b')` are equal.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.eq_of_blocks (hπ : IsWeightDecomposition ρ S π)
    {Z Z' : Module.End (RatFunc k) (V ⊗[RatFunc k] V)}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S,
      TensorProduct.map (π a) (π b) * Z * TensorProduct.map (π a') (π b') =
        TensorProduct.map (π a) (π b) * Z' * TensorProduct.map (π a') (π b')) : Z = Z' := by
  have key : ∀ Y : Module.End (RatFunc k) (V ⊗[RatFunc k] V), Y =
      ∑ a' ∈ S, ∑ b' ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        TensorProduct.map (π a) (π b) * Y * TensorProduct.map (π a') (π b') := by
    intro Y
    calc Y = 1 * Y * 1 := by rw [one_mul, mul_one]
      _ = _ := by
        rw [← hπ.sum_map_eq_one]
        simp only [Finset.sum_mul, Finset.mul_sum]
  rw [key Z, key Z']
  refine Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' =>
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h a ha b hb a' ha' b' hb'

/-- `(π_a ⊗ π_b) Dm = v^{-(a, b)} (π_a ⊗ π_b)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_mul_cartanPart (hπ : IsWeightDecomposition ρ S π)
    (A : Matrix ι ι ℤ) {a b : ι → ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    TensorProduct.map (π a) (π b) * cartanPart A S π =
      ((ratParam k ^ (-cartanExponent A a b) : (RatFunc k)ˣ) : RatFunc k) •
        TensorProduct.map (π a) (π b) := by
  rw [cartanPart, Finset.mul_sum, Finset.sum_eq_single a, Finset.mul_sum, Finset.sum_eq_single b]
  · rw [mul_smul_comm, ← TensorProduct.map_mul, hπ.mul_self a ha, hπ.mul_self b hb]
  · intro b' hb' hne
    rw [mul_smul_comm, ← TensorProduct.map_mul, hπ.mul_of_ne b b' hb hb' (Ne.symm hne),
      TensorProduct.map_zero_right, smul_zero]
  · intro h
    exact absurd hb h
  · intro a' ha' hne
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [mul_smul_comm, ← TensorProduct.map_mul, hπ.mul_of_ne a a' ha ha' (Ne.symm hne),
      TensorProduct.map_zero_left, smul_zero]
  · intro h
    exact absurd ha h

/-- `Dm (π_a ⊗ π_b) = v^{-(a, b)} (π_a ⊗ π_b)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.cartanPart_mul_proj (hπ : IsWeightDecomposition ρ S π)
    (A : Matrix ι ι ℤ) {a b : ι → ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    cartanPart A S π * TensorProduct.map (π a) (π b) =
      ((ratParam k ^ (-cartanExponent A a b) : (RatFunc k)ˣ) : RatFunc k) •
        TensorProduct.map (π a) (π b) := by
  rw [cartanPart, Finset.sum_mul, Finset.sum_eq_single a, Finset.sum_mul, Finset.sum_eq_single b]
  · rw [smul_mul_assoc, ← TensorProduct.map_mul, hπ.mul_self a ha, hπ.mul_self b hb]
  · intro b' hb' hne
    rw [smul_mul_assoc, ← TensorProduct.map_mul, hπ.mul_of_ne b' b hb' hb hne,
      TensorProduct.map_zero_right, smul_zero]
  · intro h
    exact absurd hb h
  · intro a' ha' hne
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [smul_mul_assoc, ← TensorProduct.map_mul, hπ.mul_of_ne a' a ha' ha hne,
      TensorProduct.map_zero_left, smul_zero]
  · intro h
    exact absurd ha h

/-- The `(a, b)`-block of `Dm M` is `v^{-(a, b)}` times the `(a, b)`-block of `M`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.block_cartanPart_mul (hπ : IsWeightDecomposition ρ S π)
    (A : Matrix ι ι ℤ) {a b : ι → ℤ} (ha : a ∈ S) (hb : b ∈ S) (a' b' : ι → ℤ)
    (x y : Module.End (RatFunc k) V) :
    TensorProduct.map (π a) (π b) * (cartanPart A S π * TensorProduct.map x y) *
        TensorProduct.map (π a') (π b') =
      ((ratParam k ^ (-cartanExponent A a b) : (RatFunc k)ˣ) : RatFunc k) •
        TensorProduct.map (π a * x * π a') (π b * y * π b') := by
  rw [← mul_assoc, hπ.proj_mul_cartanPart A ha hb, smul_mul_assoc, smul_mul_assoc,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul]

/-- The `(a', b')`-block of `M Dm` is `v^{-(a', b')}` times the corresponding block of `M`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.block_mul_cartanPart (hπ : IsWeightDecomposition ρ S π)
    (A : Matrix ι ι ℤ) (a b : ι → ℤ) {a' b' : ι → ℤ} (ha' : a' ∈ S) (hb' : b' ∈ S)
    (x y : Module.End (RatFunc k) V) :
    TensorProduct.map (π a) (π b) * (TensorProduct.map x y * cartanPart A S π) *
        TensorProduct.map (π a') (π b') =
      ((ratParam k ^ (-cartanExponent A a' b') : (RatFunc k)ˣ) : RatFunc k) •
        TensorProduct.map (π a * x * π a') (π b * y * π b') := by
  rw [mul_assoc, mul_assoc, hπ.cartanPart_mul_proj A ha' hb', mul_smul_comm, mul_smul_comm,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_assoc, mul_assoc]

/-- For the rows `±e_i` of `±1`, we have `e_i · w = w_i` and `(-e_i) · w = -w_i`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem one_row_dotProduct (i : ι) (w : ι → ℤ) :
    (1 : Matrix ι ι ℤ) i ⬝ᵥ w = w i ∧ (-(1 : Matrix ι ι ℤ) i) ⬝ᵥ w = -w i := by
  constructor
  · simp [dotProduct, Matrix.one_apply]
  · simp [dotProduct, Matrix.one_apply]

/-- The Cartan part built from a weight decomposition meets the five rules `IsCartanPart` that the
braiding `Ř = Θ_V P Dm` needs: `Dm (E_i ⊗ 1) = (E_i ⊗ K_{α_i}⁻¹) Dm`, `Dm (K_{α_i} ⊗ E_i) =
(1 ⊗ E_i) Dm`, the two rules for `F_i`, and `[Dm, K_μ ⊗ K_μ] = 0`; for any Cartan datum whose
Gram matrix is invertible over `ℚ` (every datum of finite type).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_cartanPart (hπ : IsWeightDecomposition ρ S π) (hdet : (Matrix.of D.pairing).det ≠ 0) :
    QuasiRAction.IsCartanPart ρ (cartanPart (Matrix.of D.pairing) S π) := by
  have hA := gram_transpose D
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · refine hπ.eq_of_blocks fun a ha b hb a' ha' b' hb' => ?_
    rw [hπ.block_cartanPart_mul _ ha hb, hπ.block_mul_cartanPart _ _ _ ha' hb', mul_one,
      hπ.proj_K_proj _ _ hb', TensorProduct.map_smul_right, smul_smul]
    by_cases hbb : b = b'
    · subst hbb
      by_cases haa : a = a' + rootWeight (Matrix.of D.pairing) i
      · subst haa
        rw [← Units.val_mul, ← zpow_add, cartanExponent_add_left _ hA hdet,
          (one_row_dotProduct i b).2, neg_add]
      · rw [hπ.proj_E_proj ha ha' i haa, TensorProduct.map_zero_left, smul_zero, smul_zero]
    · rw [hπ.mul_of_ne b b' hb hb' hbb, TensorProduct.map_zero_right, smul_zero, smul_zero]
  · refine hπ.eq_of_blocks fun a ha b hb a' ha' b' hb' => ?_
    rw [hπ.block_cartanPart_mul _ ha hb, hπ.block_mul_cartanPart _ _ _ ha' hb', mul_one,
      hπ.proj_K_proj _ _ ha', TensorProduct.map_smul_left, smul_smul]
    by_cases haa : a = a'
    · subst haa
      by_cases hbb : b = b' + rootWeight (Matrix.of D.pairing) i
      · subst hbb
        rw [← Units.val_mul, ← zpow_add, cartanExponent_add_right _ hdet,
          (one_row_dotProduct i a).1, neg_add, neg_add_cancel_right]
      · rw [hπ.proj_E_proj hb hb' i hbb, TensorProduct.map_zero_right, smul_zero, smul_zero]
    · rw [hπ.mul_of_ne a a' ha ha' haa, TensorProduct.map_zero_left, smul_zero, smul_zero]
  · refine hπ.eq_of_blocks fun a ha b hb a' ha' b' hb' => ?_
    rw [hπ.block_cartanPart_mul _ ha hb, hπ.block_mul_cartanPart _ _ _ ha' hb', mul_one,
      hπ.proj_K_proj _ _ hb', TensorProduct.map_smul_right, smul_smul]
    by_cases hbb : b = b'
    · subst hbb
      by_cases haa : a + rootWeight (Matrix.of D.pairing) i = a'
      · subst haa
        rw [← Units.val_mul, ← zpow_add, cartanExponent_add_left _ hA hdet,
          (one_row_dotProduct i b).2, neg_add]
      · rw [hπ.proj_F_proj ha ha' i haa, TensorProduct.map_zero_left, smul_zero, smul_zero]
    · rw [hπ.mul_of_ne b b' hb hb' hbb, TensorProduct.map_zero_right, smul_zero, smul_zero]
  · refine hπ.eq_of_blocks fun a ha b hb a' ha' b' hb' => ?_
    rw [hπ.block_cartanPart_mul _ ha hb, hπ.block_mul_cartanPart _ _ _ ha' hb', mul_one,
      hπ.proj_K_proj _ _ ha', TensorProduct.map_smul_left, smul_smul]
    by_cases haa : a = a'
    · subst haa
      by_cases hbb : b + rootWeight (Matrix.of D.pairing) i = b'
      · subst hbb
        rw [← Units.val_mul, ← zpow_add, cartanExponent_add_right _ hdet,
          (one_row_dotProduct i a).1, neg_add, neg_add_cancel_right]
      · rw [hπ.proj_F_proj hb hb' i hbb, TensorProduct.map_zero_right, smul_zero, smul_zero]
    · rw [hπ.mul_of_ne a a' ha ha' haa, TensorProduct.map_zero_left, smul_zero, smul_zero]
  · show cartanPart (Matrix.of D.pairing) S π * _ = _ * cartanPart (Matrix.of D.pairing) S π
    refine hπ.eq_of_blocks fun a ha b hb a' ha' b' hb' => ?_
    rw [hπ.block_cartanPart_mul _ ha hb, hπ.block_mul_cartanPart _ _ _ ha' hb',
      hπ.proj_K_proj _ _ ha', hπ.proj_K_proj _ _ hb']
    by_cases haa : a = a'
    · by_cases hbb : b = b'
      · subst haa hbb
        rfl
      · rw [hπ.mul_of_ne b b' hb hb' hbb, smul_zero, TensorProduct.map_zero_right, smul_zero,
          smul_zero]
    · rw [hπ.mul_of_ne a a' ha ha' haa, smul_zero, TensorProduct.map_zero_left, smul_zero,
        smul_zero]

end CartanPart

section Theta

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]
  {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

/-- An operator `X` with `ρ(K_β) X = v^{β · d} X ρ(K_β)` for every `β` shifts the weight by `d`:
`π_a X π_w = 0` unless `a = w + d`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_mul_proj_eq_zero (hπ : IsWeightDecomposition ρ S π)
    {X : Module.End (RatFunc k) V} {d : ι → ℤ}
    (hX : ∀ β : ι → ℤ, ρ (K β) * X =
      ((ratParam k ^ (β ⬝ᵥ d) : (RatFunc k)ˣ) : RatFunc k) • (X * ρ (K β)))
    {a w : ι → ℤ} (ha : a ∈ S) (hw : w ∈ S) (hne : a ≠ w + d) : π a * X * π w = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine eq_zero_of_smul_eq (c := ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k))
    (c' := ((ratParam k ^ (Pi.single j 1 ⬝ᵥ d + Pi.single j 1 ⬝ᵥ w) :
      (RatFunc k)ˣ) : RatFunc k)) ?_ ?_
  · intro h
    apply hj
    have e := ratParam_zpow_inj h
    simp only [single_dotProduct, one_mul, Pi.add_apply] at e ⊢
    rw [e, add_comm]
  · calc ((ratParam k ^ (Pi.single j 1 ⬝ᵥ a) : (RatFunc k)ˣ) : RatFunc k) • (π a * X * π w)
        = π a * (ρ (K (Pi.single j 1)) * X) * π w := by
          rw [← mul_assoc, hπ.mul_K _ ha, smul_mul_assoc, smul_mul_assoc]
      _ = _ := by
          rw [hX, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
            hπ.K_mul _ w hw, mul_smul_comm, mul_smul_comm, smul_smul, ← Units.val_mul,
            ← zpow_add]
          simp only [mul_assoc]

end Theta

section Unipotent

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]
  {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

/-- An element of the positive part `U⁺` (the subalgebra generated by the `E_i`) moves weights up
by `A μ` with `μ ∈ ℕ^I`: if `π_a ρ(x) π_w ≠ 0` then `a = w + A μ` for some `μ ≥ 0`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem IsWeightDecomposition.proj_positivePart_proj (hπ : IsWeightDecomposition ρ S π)
    {x : UqRoot k (Matrix.of D.pairing)} (hx : x ∈ positivePart k (Matrix.of D.pairing) (Matrix.of D.pairing) 1) :
    ∀ a ∈ S, ∀ w ∈ S, π a * ρ x * π w ≠ 0 →
      ∃ μ : ι → ℕ, a = w + (Matrix.of D.pairing) *ᵥ fun i => (μ i : ℤ) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro a ha w hw hne
    refine ⟨Pi.single i 1, ?_⟩
    by_contra hc
    apply hne
    refine hπ.proj_E_proj ha hw i fun h => hc ?_
    rw [h, rootWeight_eq_mulVec]
    congr 2
    funext j
    simp [Pi.single_apply]
  | algebraMap r =>
    intro a ha w hw hne
    refine ⟨0, ?_⟩
    by_contra hc
    apply hne
    have hz : ((Matrix.of D.pairing) *ᵥ fun i => (((0 : ι → ℕ) i : ℕ) : ℤ)) = 0 := by
      ext j
      simp [Matrix.mulVec, dotProduct]
    have haw : a ≠ w := fun h => hc (by rw [h, hz, add_zero])
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      hπ.mul_of_ne a w ha hw haw, smul_zero]
  | add x y _ _ hx hy =>
    intro a ha w hw hne
    rw [map_add, mul_add, add_mul] at hne
    by_cases h : π a * ρ x * π w = 0
    · rw [h, zero_add] at hne
      exact hy a ha w hw hne
    · exact hx a ha w hw h
  | mul x y _ _ hx hy =>
    intro a ha w hw hne
    have hsum : π a * ρ (x * y) * π w = ∑ b ∈ S, (π a * ρ x * π b) * (π b * ρ y * π w) := by
      calc π a * ρ (x * y) * π w = π a * ρ x * (∑ b ∈ S, π b) * ρ y * π w := by
            rw [hπ.sum_eq_one, mul_one, map_mul]
            simp only [mul_assoc]
        _ = _ := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b hb => ?_
            conv_lhs => rw [← hπ.mul_self b hb]
            simp only [mul_assoc]
    rw [hsum] at hne
    obtain ⟨b, hb, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : π a * ρ x * π b ≠ 0 := fun h => hne' (by rw [h, zero_mul])
    have h2 : π b * ρ y * π w ≠ 0 := fun h => hne' (by rw [h, mul_zero])
    obtain ⟨μ₁, e₁⟩ := hx a ha b hb h1
    obtain ⟨μ₂, e₂⟩ := hy b hb w hw h2
    refine ⟨μ₁ + μ₂, ?_⟩
    rw [e₁, e₂, add_assoc, ← Matrix.mulVec_add]
    congr 2
    funext j
    simp only [Pi.add_apply, Nat.cast_add]
    ring

/-- The height `h(w) = det A · Σ_i (adj(A) w)_i` of a weight `w`: for `A` the Gram matrix of a
Cartan datum and `det A ≠ 0`, it grows by `det(A)² Σ μ_i > 0` along `w ↦ w + A μ`, `0 ≠ μ ≥ 0`
(`height_add_mulVec`), so the positive part raises it.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def height (A : Matrix ι ι ℤ) (w : ι → ℤ) : ℤ := A.det * ∑ i, (A.adjugate *ᵥ w) i

/-- `h(w + A μ) = h(w) + det(A)² Σ μ_i`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem height_add_mulVec (A : Matrix ι ι ℤ) (w μ : ι → ℤ) :
    height A (w + A *ᵥ μ) = height A w + A.det * A.det * ∑ i, μ i := by
  rw [height, height, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Unipotent

end QuantumGroup.WeightCartan
