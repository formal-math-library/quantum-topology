import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tensor powers of the vector representation

For a finite set `C` of places, a family of square matrices acts on functions `(C → ι) → R` place
by place. The constant families give the tensor power of the vector representation; the sum of the
families that are `X` at one place and `1` elsewhere gives the action of the Lie algebra. The
quadratic Casimir element commutes with the tensor power of every invertible matrix, and a matrix
that commutes with the tensor powers of all unitary matrices commutes with the Lie algebra action.

## Main results

* `Canon.UnitaryGroup.slotMatrix_conj_casimir`
* `Canon.UnitaryGroup.commute_infinitesimal_of_commute_unitary`
-/

noncomputable section

namespace Canon.UnitaryGroup

open Matrix Function

variable {ι C R : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] [CommRing R]

/-- The action of a family of matrices on functions `(C → ι) → R`, place by place. -/
def slotMatrix (h : C → Matrix ι ι R) : Matrix (C → ι) (C → ι) R :=
  of fun φ ψ => ∏ c, h c (φ c) (ψ c)

omit [Fintype ι] [DecidableEq ι] [DecidableEq C] in
theorem slotMatrix_apply (h : C → Matrix ι ι R) (φ ψ : C → ι) :
    slotMatrix h φ ψ = ∏ c, h c (φ c) (ψ c) := rfl

omit [DecidableEq ι] in
theorem slotMatrix_mul (h h' : C → Matrix ι ι R) :
    slotMatrix h * slotMatrix h' = slotMatrix (h * h') := by
  ext φ ψ
  simp only [Matrix.mul_apply, slotMatrix_apply, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun c j => h c (φ c) j * h' c j (ψ c)).symm

omit [Fintype ι] [DecidableEq C] in
theorem slotMatrix_diagonal (x : C → ι → R) :
    slotMatrix (fun c => diagonal (x c)) = diagonal fun φ : C → ι => ∏ c, x c (φ c) := by
  ext φ ψ
  rcases eq_or_ne φ ψ with rfl | h
  · simp [slotMatrix_apply]
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, slotMatrix_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (diagonal_apply_ne _ hc)

omit [Fintype ι] [DecidableEq C] in
theorem slotMatrix_one : slotMatrix (1 : C → Matrix ι ι R) = 1 := by
  have h : (1 : C → Matrix ι ι R) = fun _ => diagonal fun _ => 1 := funext fun _ => by simp
  rw [h, slotMatrix_diagonal]
  simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq C] in
theorem slotMatrix_comp_perm (h : C → Matrix ι ι R) (σ : Equiv.Perm C) (φ ψ : C → ι) :
    slotMatrix (h ∘ σ) (φ ∘ σ) (ψ ∘ σ) = slotMatrix h φ ψ :=
  Equiv.prod_comp σ fun c => h c (φ c) (ψ c)

omit [Fintype ι] [DecidableEq ι] in
theorem slotMatrix_update (h : C → Matrix ι ι R) (c : C) (X : Matrix ι ι R) (φ ψ : C → ι) :
    slotMatrix (update h c X) φ ψ =
      X (φ c) (ψ c) * ∏ d ∈ Finset.univ.erase c, h d (φ d) (ψ d) := by
  rw [slotMatrix_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self]
  exact congrArg _ (Finset.prod_congr rfl fun d hd => by
    rw [update_of_ne (Finset.ne_of_mem_erase hd)])

omit [Fintype ι] [DecidableEq ι] in
theorem slotMatrix_update_add (h : C → Matrix ι ι R) (c : C) (X Y : Matrix ι ι R) :
    slotMatrix (update h c (X + Y)) = slotMatrix (update h c X) + slotMatrix (update h c Y) := by
  ext φ ψ
  simp [slotMatrix_update, add_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem slotMatrix_update_smul (h : C → Matrix ι ι R) (c : C) (a : R) (X : Matrix ι ι R) :
    slotMatrix (update h c (a • X)) = a • slotMatrix (update h c X) := by
  ext φ ψ
  simp [slotMatrix_update, mul_assoc]

/-- The action of the Lie algebra of matrices: the sum over the places. -/
def infinitesimal : Matrix ι ι R →ₗ[R] Matrix (C → ι) (C → ι) R where
  toFun X := ∑ c, slotMatrix (update 1 c X)
  map_add' X Y := by simp [slotMatrix_update_add, Finset.sum_add_distrib]
  map_smul' a X := by simp [slotMatrix_update_smul, Finset.smul_sum]

omit [Fintype ι] in
theorem infinitesimal_apply (X : Matrix ι ι R) :
    (infinitesimal X : Matrix (C → ι) (C → ι) R) = ∑ c, slotMatrix (update 1 c X) := rfl

omit [Fintype ι] in
theorem infinitesimal_diagonal (x : ι → R) :
    (infinitesimal (diagonal x) : Matrix (C → ι) (C → ι) R) =
      diagonal fun φ => ∑ c, x (φ c) := by
  have h (c : C) : update (1 : C → Matrix ι ι R) c (diagonal x) =
      fun d => diagonal (update (1 : C → ι → R) c x d) := by
    funext d; rcases eq_or_ne d c with rfl | hd <;> simp [*]
  simp only [infinitesimal_apply, h, slotMatrix_diagonal]
  ext φ ψ
  rcases eq_or_ne φ ψ with rfl | hne
  · simp only [Matrix.sum_apply, diagonal_apply_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_eq_single c (fun d _ hd => by simp [hd]) (by simp)]
    simp
  · simp [Matrix.sum_apply, hne]

omit [Fintype ι] in
/-- The action of the Lie algebra is unchanged by a permutation of the places. -/
theorem infinitesimal_comp_perm (X : Matrix ι ι R) (σ : Equiv.Perm C) (φ ψ : C → ι) :
    infinitesimal X (φ ∘ σ) (ψ ∘ σ) = infinitesimal X φ ψ := by
  simp only [infinitesimal_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv σ _ _ fun c => ?_
  rw [← slotMatrix_comp_perm (update 1 (σ c) X) σ φ ψ]
  congr 2
  funext d
  simp [update_apply, σ.injective.eq_iff]

theorem slotMatrix_mul_infinitesimal (g X : Matrix ι ι R) :
    slotMatrix (fun _ : C => g) * infinitesimal X =
      ∑ c, slotMatrix (update (fun _ : C => g) c (g * X)) := by
  rw [infinitesimal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [slotMatrix_mul]
  congr 1
  funext d; rcases eq_or_ne d c with rfl | hd <;> simp [*]

theorem infinitesimal_mul_slotMatrix (g X : Matrix ι ι R) :
    infinitesimal X * slotMatrix (fun _ : C => g) =
      ∑ c, slotMatrix (update (fun _ : C => g) c (X * g)) := by
  rw [infinitesimal_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [slotMatrix_mul]
  congr 1
  funext d; rcases eq_or_ne d c with rfl | hd <;> simp [*]

/-- The tensor power intertwines the action of `X` with that of `Y` when `g X = Y g`. -/
theorem slotMatrix_mul_infinitesimal_comm {g X Y : Matrix ι ι R} (h : g * X = Y * g) :
    slotMatrix (fun _ : C => g) * infinitesimal X =
      infinitesimal Y * slotMatrix (fun _ : C => g) := by
  rw [slotMatrix_mul_infinitesimal, infinitesimal_mul_slotMatrix, h]

/-- A matrix unit moves the weights along a root. -/
theorem single_smul_comm (x : ι → R) (i j : ι) :
    x j • (slotMatrix (fun _ : C => diagonal x) * infinitesimal (single i j (1 : R))) =
      x i • (infinitesimal (single i j (1 : R)) * slotMatrix (fun _ : C => diagonal x)) := by
  rw [slotMatrix_mul_infinitesimal, infinitesimal_mul_slotMatrix, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← slotMatrix_update_smul, ← slotMatrix_update_smul]
  congr 2
  ext a b
  rw [Matrix.smul_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal]
  simp only [Matrix.single, of_apply, smul_eq_mul]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab; ring
  · ring

/-- The action of the Lie algebra is a homomorphism of Lie algebras. -/
theorem infinitesimal_commutator (X Y : Matrix ι ι R) :
    infinitesimal X * infinitesimal Y - infinitesimal Y * infinitesimal X =
      (infinitesimal (X * Y - Y * X) : Matrix (C → ι) (C → ι) R) := by
  simp only [infinitesimal_apply, Finset.sum_mul, Finset.mul_sum, slotMatrix_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · have hm (A B : Matrix ι ι R) :
        Function.update (1 : C → Matrix ι ι R) c A * Function.update (1 : C → Matrix ι ι R) c B =
          Function.update (1 : C → Matrix ι ι R) c (A * B) := by
      funext d; rcases eq_or_ne d c with rfl | hd <;> simp [*]
    rw [hm, hm, sub_eq_iff_eq_add, ← slotMatrix_update_add, sub_add_cancel]
  · intro d _ hd
    rw [sub_eq_zero]
    congr 1
    funext e
    rcases eq_or_ne e c with rfl | he <;> rcases eq_or_ne e d with rfl | he' <;> simp_all
  · simp

/-- The quadratic Casimir element. -/
def casimir : Matrix (C → ι) (C → ι) R :=
  ∑ i, ∑ j, infinitesimal (single i j (1 : R)) * infinitesimal (single j i (1 : R))

/-- The Casimir element commutes with the tensor power of every invertible matrix. -/
theorem slotMatrix_conj_casimir {g h : Matrix ι ι R} (hgh : g * h = 1) (hhg : h * g = 1) :
    slotMatrix (fun _ : C => g) * casimir = casimir * slotMatrix (fun _ : C => g) := by
  have key (X : Matrix ι ι R) : slotMatrix (fun _ : C => g) * infinitesimal X =
      infinitesimal (g * X * h) * slotMatrix (fun _ : C => g) :=
    slotMatrix_mul_infinitesimal_comm (by rw [mul_assoc, hhg, mul_one])
  have hs (i j : ι) : g * single i j (1 : R) * h =
      ∑ k, ∑ l, (g k i * h j l) • single k l (1 : R) := by
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single, mul_comm, ite_and]
  calc slotMatrix (fun _ : C => g) * casimir
      = (∑ i, ∑ j, infinitesimal (g * single i j (1 : R) * h) *
          infinitesimal (g * single j i (1 : R) * h)) * slotMatrix (fun _ : C => g) := by
        simp only [casimir, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, key]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, key, ← mul_assoc]
    _ = _ := ?_
  congr 1
  simp only [hs, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, casimir]
  calc _ = ∑ p : ι × ι, ∑ q : ι × ι × ι × ι,
        (g q.2.2.1 p.1 * h p.2 q.2.2.2 * (g q.1 p.2 * h p.1 q.2.1)) •
          (infinitesimal (single q.2.2.1 q.2.2.2 (1 : R)) *
            infinitesimal (single q.1 q.2.1 (1 : R)) : Matrix (C → ι) (C → ι) R) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : ι × ι × ι × ι, ((g * h) q.2.2.1 q.2.1 * (g * h) q.1 q.2.2.2) •
          (infinitesimal (single q.2.2.1 q.2.2.2 (1 : R)) *
            infinitesimal (single q.1 q.2.1 (1 : R)) : Matrix (C → ι) (C → ι) R) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hgh, one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact Finset.sum_comm

section Complex

open scoped ComplexConjugate

omit [Fintype ι] [DecidableEq ι] [DecidableEq C] in
theorem slotMatrix_conjTranspose (h : C → Matrix ι ι ℂ) :
    (slotMatrix h)ᴴ = slotMatrix fun c => (h c)ᴴ := by
  ext φ ψ
  simp [slotMatrix_apply, conjTranspose_apply]

omit [Fintype ι] in
theorem hasDerivAt_slotMatrix {γ : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} (h0 : γ 0 = 1)
    (hγ : ∀ a b, HasDerivAt (fun t => γ t a b) (X a b) 0) (φ ψ : C → ι) :
    HasDerivAt (fun t => slotMatrix (fun _ : C => γ t) φ ψ) (infinitesimal X φ ψ) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset C))
    (f := fun c t => γ t (φ c) (ψ c)) fun c _ => hγ (φ c) (ψ c)
  simp only [slotMatrix_apply]
  refine h.congr_deriv ?_
  simp [infinitesimal_apply, Matrix.sum_apply, slotMatrix_update, h0, mul_comm]

/-- A matrix that commutes with the tensor powers of all unitary matrices commutes with the action
of every matrix. -/
theorem commute_infinitesimal_of_commute_unitary {P : Matrix (C → ι) (C → ι) ℂ}
    (hP : ∀ g ∈ unitaryGroup ι ℂ, Commute P (slotMatrix fun _ : C => g)) (X : Matrix ι ι ℂ) :
    Commute P (infinitesimal X) := by
  have hcurve {p q : Matrix ι ι ℂ} (hp : star p = p) (hq : star q = -q) (hpp : p * p = p)
      (hpq : p * q = q) (hqp : q * p = q) (hqq : q * q = -p) : Commute P (infinitesimal q) := by
    set γ : ℝ → Matrix ι ι ℂ := fun t =>
      1 + ((Real.cos t : ℂ) - 1) • p + (Real.sin t : ℂ) • q with hγdef
    have hu (t : ℝ) : γ t ∈ unitaryGroup ι ℂ := by
      have hc : ((Real.cos t : ℂ) - 1) + ((Real.cos t : ℂ) - 1) +
          ((Real.cos t : ℂ) - 1) * ((Real.cos t : ℂ) - 1) +
            (Real.sin t : ℂ) * (Real.sin t : ℂ) = 0 := by
        have h1 : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq t
        linear_combination h1
      rw [mem_unitaryGroup_iff]
      simp only [hγdef, star_add, star_one, star_smul, hp, hq, Complex.star_def, map_sub,
        Complex.conj_ofReal, map_one]
      generalize ((Real.cos t : ℂ) - 1) = u at hc
      generalize (Real.sin t : ℂ) = s at hc
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, mul_neg, smul_neg, hpp, hpq, hqp, hqq]
      match_scalars <;> first | ring1 | linear_combination hc
    have hd (a b : ι) : HasDerivAt (fun t => γ t a b) (q a b) 0 := by
      have hs := ((Real.hasDerivAt_sin (0 : ℝ)).ofReal_comp).mul_const (q a b)
      have hc := (((Real.hasDerivAt_cos (0 : ℝ)).ofReal_comp).sub_const (1 : ℂ)).mul_const (p a b)
      simpa [hγdef] using ((hc.const_add ((1 : Matrix ι ι ℂ) a b)).fun_add hs)
    have h0 : γ 0 = 1 := by simp [hγdef]
    ext φ ψ
    refine HasDerivAt.unique (f := fun t => (P * slotMatrix fun _ : C => γ t) φ ψ) (x := (0 : ℝ))
      ?_ ?_
    · simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun χ _ => (hasDerivAt_slotMatrix h0 hd χ ψ).const_mul _
    · rw [funext fun t => congrArg (fun M : Matrix (C → ι) (C → ι) ℂ => M φ ψ) (hP _ (hu t)).eq]
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun χ _ => (hasDerivAt_slotMatrix h0 hd φ χ).mul_const _
  have hdiag (i : ι) : Commute P (infinitesimal (single i i (1 : ℂ))) := by
    have h := hcurve (p := single i i (1 : ℂ)) (q := Complex.I • single i i (1 : ℂ))
      (by simp [star_eq_conjTranspose]) (by simp [star_eq_conjTranspose, single_neg]) (by simp)
      (by simp) (by simp) (by simp [single_neg])
    rw [map_smul] at h
    simpa [smul_smul] using h.smul_right (-Complex.I)
  have hunit (i j : ι) : Commute P (infinitesimal (single i j (1 : ℂ))) := by
    rcases eq_or_ne i j with rfl | hij
    · exact hdiag i
    have h₁ := hcurve (p := single i i (1 : ℂ) + single j j 1)
      (q := single i j (1 : ℂ) - single j i 1)
      (by simp [star_eq_conjTranspose]) (by simp [star_eq_conjTranspose])
      (by simp [add_mul, mul_add, hij, hij.symm]) (by simp [add_mul, mul_sub, hij, hij.symm])
      (by simp [sub_mul, mul_add, hij, hij.symm]; abel)
      (by simp [sub_mul, mul_sub, hij, hij.symm]; abel)
    have h₂ := hcurve (p := single i i (1 : ℂ) + single j j 1)
      (q := Complex.I • (single i j (1 : ℂ) + single j i 1))
      (by simp [star_eq_conjTranspose]) (by simp [star_eq_conjTranspose, single_neg, add_comm])
      (by simp [add_mul, mul_add, hij, hij.symm]) (by simp [add_mul, mul_add, hij, hij.symm])
      (by simp [add_mul, mul_add, hij, hij.symm, add_comm])
      (by simp [add_mul, mul_add, hij, hij.symm, single_neg])
    have h := (h₁.add_right (by simpa only [map_smul] using h₂.smul_right (-Complex.I))).smul_right
      (1 / 2 : ℂ)
    refine (congrArg (Commute P) ?_).mp h
    simp only [← map_smul, ← map_add]
    congr 1
    ext a b
    simp [single_neg, mul_add]
    ring
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1 : ℂ) by simp, map_smul]
  exact (hunit i j).smul_right _

end Complex

end Canon.UnitaryGroup
