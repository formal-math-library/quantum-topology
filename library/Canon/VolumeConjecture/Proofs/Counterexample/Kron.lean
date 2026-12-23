import Canon.VolumeConjecture.Proofs.Counterexample.QuasiR

/-!
# Tensor products of intertwiners

A family of matrices, one at every site, has a tensor product.  If every member intertwines two
weight representations of quantum `sl₂`, then their tensor product carries the `R`-matrices and
the braidings of one tensor power to those of the other; an exchange of sites permutes the
family.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.kron`: the tensor product of a family of matrices.
* `ConjectureProofs.VolumeConjecture.Cable.Intertwines`: a matrix that preserves the weights and
  carries `E` and `F` to `E` and `F`.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.repBraiding_mul_kron`: braidings pass through a
  tensor product of intertwiners.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The tensor product of a family of matrices, one at every site. -/
def kron (f : ι → Matrix J I 𝕜) : Matrix (ι → J) (ι → I) 𝕜 :=
  Matrix.of fun β α => ∏ l, f l (β l) (α l)

omit [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Entries of a tensor product of matrices. -/
theorem kron_apply (f : ι → Matrix J I 𝕜) (β : ι → J) (α : ι → I) :
    kron f β α = ∏ l, f l (β l) (α l) :=
  rfl

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Tensor products multiply site by site. -/
theorem kron_mul (f : ι → Matrix J I 𝕜) (g : ι → Matrix I L 𝕜) :
    kron f * kron g = kron fun l => f l * g l := by
  ext β α
  simp only [Matrix.mul_apply, kron_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun γ _ => Finset.prod_mul_distrib.symm

omit [Fintype I] in
/-- An operator at one site is the tensor product of that operator and identity matrices. -/
theorem single_eq_kron (i : ι) (X : Matrix I I 𝕜) :
    single i X = kron (Function.update (fun _ : ι => (1 : Matrix I I 𝕜)) i X) := by
  ext β α
  rw [single_apply, kron_apply]
  by_cases h : ∀ l, l ≠ i → β l = α l
  · rw [if_pos h, Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro l _ hl
      rw [Function.update_of_ne hl, h l hl, Matrix.one_apply_eq]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  · rw [if_neg h]
    push Not at h
    obtain ⟨l, hl, hne⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ l) ?_).symm
    rw [Function.update_of_ne hl, Matrix.one_apply_ne hne]

/-- An operator at one site passes through a tensor product of matrices that intertwine it. -/
theorem single_mul_kron (f : ι → Matrix J I 𝕜) (i : ι) {X : Matrix J J 𝕜} {Y : Matrix I I 𝕜}
    (h : X * f i = f i * Y) : single i X * kron f = kron f * single i Y := by
  rw [single_eq_kron, single_eq_kron, kron_mul, kron_mul]
  congr 1
  funext l
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self, Function.update_self, h]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl, Matrix.one_mul, Matrix.mul_one]


/-- A matrix that intertwines two weight representations: its nonzero entries join equal weights
and it carries `E` and `F` to `E` and `F`. -/
structure Intertwines (wJ : J → ℤ) (EJ FJ : Matrix J J 𝕜) (wI : I → ℤ) (EI FI : Matrix I I 𝕜)
    (f : Matrix J I 𝕜) : Prop where
  /-- Nonzero entries join equal weights. -/
  wt : ∀ b a, f b a ≠ 0 → wJ b = wI a
  /-- `E` passes through. -/
  hE : EJ * f = f * EI
  /-- `F` passes through. -/
  hF : FJ * f = f * FI

variable {wJ : J → ℤ} {EJ FJ : Matrix J J 𝕜} {wI : I → ℤ} {EI FI : Matrix I I 𝕜}
  {f : ι → Matrix J I 𝕜}

/-- The twists pass through a tensor product of intertwiners. -/
theorem repTwist_mul_kron (s : 𝕜ˣ) (h : ∀ l, Intertwines wJ EJ FJ wI EI FI (f l)) (i j : ι) :
    repTwist s wJ i j * kron f = kron f * repTwist s wI i j := by
  ext β α
  rw [repTwist, repTwist, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : kron f β α = 0
  · rw [h0, mul_zero, zero_mul]
  · have hl : ∀ l, wJ (β l) = wI (α l) := fun l =>
      (h l).wt _ _ fun hz => h0 (Finset.prod_eq_zero (Finset.mem_univ l) hz)
    rw [hl i, hl j, mul_comm]

/-- The `R`-matrices pass through a tensor product of intertwiners. -/
theorem repR_mul_kron (v s : 𝕜ˣ) (M : ℕ) (h : ∀ l, Intertwines wJ EJ FJ wI EI FI (f l))
    (i j : ι) : repR v s wJ EJ FJ M i j * kron f = kron f * repR v s wI EI FI M i j := by
  have hθ : theta (fun i : ι => singleHom i) EJ FJ (coeff v) M i j * kron f =
      kron f * theta (fun i : ι => singleHom i) EI FI (coeff v) M i j := by
    unfold theta
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, singleHom_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hp : ∀ {A : Matrix (ι → J) (ι → J) 𝕜} {A' : Matrix (ι → I) (ι → I) 𝕜},
        A * kron f = kron f * A' → A ^ m * kron f = kron f * A' ^ m := by
      intro A A' hA
      clear * - hA
      induction m with
      | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
      | succ m ih =>
        rw [pow_succ, pow_succ, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, hp (single_mul_kron f j (h j).hF), ← Matrix.mul_assoc,
      hp (single_mul_kron f i (h i).hE), Matrix.mul_assoc]
  unfold repR rmat
  rw [Matrix.mul_assoc, repTwist_mul_kron s h, ← Matrix.mul_assoc, hθ, Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
/-- A reordering of the sites permutes the members of a tensor product. -/
theorem permRows_mul_kron (σ : Equiv.Perm ι) {A : Matrix (ι → J) (ι → J) 𝕜}
    {A' : Matrix (ι → I) (ι → I) 𝕜} (h : A * kron f = kron f * A') :
    permRows σ A * kron f = kron (fun l => f (σ.symm l)) * permRows σ A' := by
  ext β α
  have h1 := congrFun (congrFun h (β ∘ σ)) α
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1 ⊢
  refine h1.trans ?_
  refine Fintype.sum_equiv (relabel σ).symm _ _ fun γ => ?_
  rw [permRows_apply, kron_apply, kron_apply]
  congr 1
  · rw [← Equiv.prod_comp σ fun l => f (σ.symm l) (β l) ((relabel σ).symm γ l)]
    simp [relabel_symm_apply]
  · congr 1
    funext l
    simp [relabel_symm_apply]

/-- The braidings pass through a tensor product of intertwiners, and exchange two of them. -/
theorem repBraiding_mul_kron (v s : 𝕜ˣ) (M : ℕ) (h : ∀ l, Intertwines wJ EJ FJ wI EI FI (f l))
    (i j : ι) :
    repBraiding v s wJ EJ FJ M i j * kron f =
      kron (fun l => f (Equiv.swap i j l)) * repBraiding v s wI EI FI M i j :=
  permRows_mul_kron (Equiv.swap i j) (repR_mul_kron v s M h i j)

end ConjectureProofs.VolumeConjecture.Cable
