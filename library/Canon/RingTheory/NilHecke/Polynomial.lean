import Canon.RingTheory.NilHecke.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# NilHecke generators acting on polynomials

The nilHecke generators are realised here as operators on `MvPolynomial (Fin (n + 1)) R`. The
variables act by multiplication, and the remaining generators act by `MvPolynomial.divDiff R i`,
which is the divided difference `∂ᵢ F = (F - sᵢ F) / (Xᵢ - Xᵢ₊₁)` in Lauda's normalisation, that
is, minus `MvPolynomial.demazure R i`. This gives `MvPolynomial.nilHeckeAction`. Since the divided
differences have square zero, commute at a distance and satisfy the braid relation, they also
define a representation `MvPolynomial.nilCoxeterAction` of the nilCoxeter algebra.

For the braid relation we take distinct variables `x`, `y`, `z`, with divided differences `f` for
the pair `(x, y)` and `g` for the pair `(y, z)`. The product of `(x - y) (x - z) (y - z)` with
`f g f` is the alternating sum over all six permutations of the three variables, and the relation
follows by comparing two such sums.

The Schubert polynomial of `w` is the image of the staircase monomial under `∂_{w⁻¹ w₀}`. Assuming
that these polynomials form a basis over the symmetric polynomials, `MvPolynomial.nilHeckeMatrix`
expresses the action through matrices with symmetric polynomial entries.
-/

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial

section ThreeVariables

variable {R ι : Type*} [CommRing R]

/-- For two disjoint pairs of variables, multiplying the composite of the divided differences by
both denominators leaves a signed sum of four terms, one for each way of permuting within the
pairs. -/
theorem mul_comp_eq_four_terms [DecidableEq ι] {p q r s : ι}
    (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    {φ ψ : MvPolynomial ι R → MvPolynomial ι R}
    (hφ : ∀ F, (X p - X q) * φ F = F - rename (swap p q) F)
    (hψ : ∀ F, (X r - X s) * ψ F = F - rename (swap r s) F)
    (F : MvPolynomial ι R) :
    (X p - X q) * (X r - X s) * φ (ψ F) = F - rename (swap r s) F -
      rename (swap p q) F + rename (swap p q) (rename (swap r s) F) := by
  have moved := congrArg (rename (swap p q)) (hψ F)
  simp only [map_mul, map_sub, rename_X, swap_apply_of_ne_of_ne hrp hrq,
    swap_apply_of_ne_of_ne hsp hsq] at moved
  linear_combination (X r - X s) * hφ (ψ F) + hψ F - moved

variable [IsDomain R] [DecidableEq ι]

/-- If `f` and `g` are the divided differences for the pairs `(a, b)` and `(b, c)`, then
multiplying `f g f` by the three differences of variables yields the alternating sum over the
permutations of `a`, `b`, `c`. -/
theorem mul_comp_eq_alternating_sum {a b c : ι}
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) {f g : MvPolynomial ι R → MvPolynomial ι R}
    (hf : ∀ F, (X a - X b) * f F = F - rename (swap a b) F)
    (hg : ∀ F, (X b - X c) * g F = F - rename (swap b c) F)
    (F : MvPolynomial ι R) :
    (X a - X b) * (X a - X c) * (X b - X c) * f (g (f F)) = F - rename (swap a b) F -
      rename (swap b c) F + rename (swap b c) (rename (swap a b) F) +
      rename (swap a b) (rename (swap b c) F) -
      rename (swap a b) (rename (swap b c) (rename (swap a b) F)) := by
  have invol : rename (swap a b) (rename (swap a b) F) = F := by
    simp only [rename_rename, ← Perm.coe_mul, swap_mul_self, Perm.coe_one, rename_id_apply]
  -- values of `f` are invariant under exchanging `a` and `b`
  have fixed : rename (swap a b) (f F) = f F := by
    have moved := congrArg (rename (swap a b)) (hf F)
    simp only [map_mul, map_sub, rename_X, swap_apply_left, swap_apply_right, invol] at moved
    refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne nab)) ?_
    linear_combination -moved - hf F
  have outer := congrArg (rename (swap a b)) (hg (f F))
  simp only [map_mul, map_sub, rename_X, swap_apply_right,
    swap_apply_of_ne_of_ne nac.symm nbc.symm, fixed] at outer
  have once := congrArg (rename (swap b c)) (hf F)
  simp only [map_mul, map_sub, rename_X, swap_apply_left,
    swap_apply_of_ne_of_ne nab nac] at once
  have twice := congrArg (rename (swap a b)) once
  simp only [map_mul, map_sub, rename_X, swap_apply_left,
    swap_apply_of_ne_of_ne nac.symm nbc.symm] at twice
  linear_combination (X a - X c) * (X b - X c) * hf (g (f F)) + (X a - X c) * hg (f F) -
    (X b - X c) * outer + hf F - once + twice

end ThreeVariables

variable (R : Type*) [CommRing R]
  [IsDomain R] {n : ℕ}

/-- The Demazure operator is characterised by `(Xᵢ₊₁ - Xᵢ) ∂ᵢ F = F - sᵢ F`. -/
theorem mul_demazure_eq_sub_rename (k : Fin n) (F : MvPolynomial (Fin (n + 1)) R) :
    (X k.succ - X k.castSucc) * demazure R k F =
      F - rename (Perm.coxeterGen n k) F :=
  Classical.epsilon_spec (exists_mul_eq_sub_rename_coxeterGen R k F)

/-- Lauda's divided difference `∂ᵢ F = (F - sᵢ F) / (Xᵢ - Xᵢ₊₁)`, obtained from the Demazure
operator by a change of sign. -/
def divDiff (k : Fin n) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) := -demazure R k

/-- The divided difference is characterised by `(Xᵢ - Xᵢ₊₁) ∂ᵢ F = F - sᵢ F`. -/
theorem mul_divDiff_eq_sub_rename (k : Fin n) (F : MvPolynomial (Fin (n + 1)) R) :
    (X k.castSucc - X k.succ) * divDiff R k F =
      F - rename (swap k.castSucc k.succ) F := by
  have base := mul_demazure_eq_sub_rename R k F
  change (X k.castSucc - X k.succ) * (-(demazure R k F)) =
    F - rename (Perm.coxeterGen n k) F
  linear_combination base

/-- The square of a divided difference vanishes, because `sᵢ` fixes every value of `∂ᵢ`. -/
theorem divDiff_sq_eq_zero (k : Fin n) :
    divDiff R k * divDiff R k = 0 := by
  have nz : (X k.castSucc - X k.succ : MvPolynomial (Fin (n + 1)) R) ≠ 0 :=
    sub_ne_zero.mpr <| (X_injective (R := R)).ne (Fin.castSucc_lt_succ (i := k)).ne
  refine LinearMap.ext fun F => ?_
  have invol : rename (swap k.castSucc k.succ) (rename (swap k.castSucc k.succ) F) = F := by
    simp only [rename_rename, ← Perm.coe_mul, swap_mul_self, Perm.coe_one, rename_id_apply]
  have moved := congrArg (rename (swap k.castSucc k.succ)) (mul_divDiff_eq_sub_rename R k F)
  simp only [map_mul, map_sub, rename_X, swap_apply_left, swap_apply_right, invol] at moved
  refine mul_left_cancel₀ (mul_ne_zero nz nz) ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  linear_combination (X k.castSucc - X k.succ) * mul_divDiff_eq_sub_rename R k (divDiff R k F) +
    mul_divDiff_eq_sub_rename R k F + moved

/-- Two divided differences commute as soon as their indices differ by at least two. -/
theorem divDiff_far_comm (k l : Fin n) (hkl : (k : ℕ) + 1 < l) :
    divDiff R k * divDiff R l = divDiff R l * divDiff R k := by
  have d₁ : l.castSucc ≠ k.castSucc := Fin.ne_of_val_ne (by simp <;> omega)
  have d₂ : l.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp <;> omega)
  have d₃ : l.succ ≠ k.castSucc := Fin.ne_of_val_ne (by simp <;> omega)
  have d₄ : l.succ ≠ k.succ := Fin.ne_of_val_ne (by simp <;> omega)
  have dk : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  have dl : l.castSucc ≠ l.succ := (Fin.castSucc_lt_succ (i := l)).ne
  have comm : Commute (swap k.castSucc k.succ) (swap l.castSucc l.succ) :=
    (Perm.disjoint_swap_swap (by simp [d₁.symm, d₂.symm, d₃.symm, d₄.symm, dk, dl])).commute
  have inj : Function.Injective (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) := X_injective
  refine LinearMap.ext fun F => ?_
  have crossing :
      rename (swap k.castSucc k.succ) (rename (swap l.castSucc l.succ) F) =
        rename (swap l.castSucc l.succ) (rename (swap k.castSucc k.succ) F) := by
    simp only [rename_rename, ← Perm.coe_mul, comm.eq]
  have kl := mul_comp_eq_four_terms d₁ d₂ d₃ d₄
    (mul_divDiff_eq_sub_rename R k) (mul_divDiff_eq_sub_rename R l) F
  have lk := mul_comp_eq_four_terms d₁.symm d₃.symm d₂.symm d₄.symm
    (mul_divDiff_eq_sub_rename R l) (mul_divDiff_eq_sub_rename R k) F
  refine mul_left_cancel₀
    (mul_ne_zero (sub_ne_zero.mpr (inj.ne dk)) (sub_ne_zero.mpr (inj.ne dl))) ?_
  simp only [Module.End.mul_apply]
  linear_combination kl - lk + crossing

/-- The braid relation for divided differences with consecutive indices. -/
theorem divDiff_neighbour_braid (k l : Fin n) (hkl : (l : ℕ) = k + 1) :
    divDiff R k * divDiff R l * divDiff R k =
      divDiff R l * divDiff R k * divDiff R l := by
  have mid : l.castSucc = k.succ := Fin.ext <| by simp [hkl]
  have ltk : k.castSucc < k.succ := Fin.castSucc_lt_succ (i := k)
  have ltl : k.succ < l.succ := by
    rw [← mid]
    exact Fin.castSucc_lt_succ (i := l)
  have d₁ := ltk.ne
  have d₂ := (ltk.trans ltl).ne
  have d₃ := ltl.ne
  have fwdL (Q : MvPolynomial (Fin (n + 1)) R) :
      (X k.succ - X l.succ) * divDiff R l Q = Q - rename (swap k.succ l.succ) Q := by
    rw [← mid]
    exact mul_divDiff_eq_sub_rename R l Q
  -- up to sign, the operators are also divided differences for the reversed pairs
  have revL (Q : MvPolynomial (Fin (n + 1)) R) :
      (X l.succ - X k.succ) * (-(divDiff R l Q)) = Q - rename (swap l.succ k.succ) Q := by
    rw [swap_comm l.succ k.succ]
    linear_combination fwdL Q
  have revK (Q : MvPolynomial (Fin (n + 1)) R) :
      (X k.succ - X k.castSucc) * (-(divDiff R k Q)) =
        Q - rename (swap k.succ k.castSucc) Q := by
    rw [swap_comm k.succ k.castSucc]
    linear_combination mul_divDiff_eq_sub_rename R k Q
  have braid : swap k.castSucc k.succ * swap k.succ l.succ * swap k.castSucc k.succ =
      swap k.succ l.succ * swap k.castSucc k.succ * swap k.succ l.succ :=
    calc swap k.castSucc k.succ * swap k.succ l.succ * swap k.castSucc k.succ
        = swap k.succ k.castSucc * swap l.succ k.succ * swap k.succ k.castSucc := by
          rw [swap_comm k.castSucc k.succ, swap_comm k.succ l.succ]
      _ = swap k.castSucc l.succ := swap_mul_swap_mul_swap d₃.symm d₂.symm
      _ = swap l.succ k.castSucc := swap_comm _ _
      _ = swap k.succ l.succ * swap k.castSucc k.succ * swap k.succ l.succ :=
          (swap_mul_swap_mul_swap d₁ d₂).symm
  have inj : Function.Injective (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) := X_injective
  refine LinearMap.ext fun F => ?_
  have longest :
      rename (swap k.castSucc k.succ)
          (rename (swap k.succ l.succ) (rename (swap k.castSucc k.succ) F)) =
        rename (swap k.succ l.succ)
          (rename (swap k.castSucc k.succ) (rename (swap k.succ l.succ) F)) := by
    simp only [rename_rename, ← Perm.coe_mul, ← mul_assoc, braid]
  have klk := mul_comp_eq_alternating_sum d₁ d₂ d₃ (g := divDiff R l)
    (mul_divDiff_eq_sub_rename R k) fwdL F
  have lkl := mul_comp_eq_alternating_sum d₃.symm d₂.symm d₁.symm
    (f := fun Q => -divDiff R l Q) (g := fun Q => -divDiff R k Q) revL revK F
  simp only [map_neg, neg_neg, swap_comm l.succ k.succ,
    swap_comm k.succ k.castSucc] at lkl
  refine mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (inj.ne d₁)) (sub_ne_zero.mpr (inj.ne d₂)))
    (sub_ne_zero.mpr (inj.ne d₃))) ?_
  simp only [Module.End.mul_apply]
  linear_combination klk - lkl - longest

/-- Elements related by `NilCoxeterAlgebra.Rel` act in the same way through the divided
differences. -/
theorem nilCoxeterRel_divDiff {v w : FreeAlgebra R (Fin n)} (hvw : NilCoxeterAlgebra.Rel R n v w) :
    FreeAlgebra.lift R (divDiff R) v =
      FreeAlgebra.lift R (divDiff R) w := by
  cases hvw with
  | sq a => simp [divDiff_sq_eq_zero R a]
  | comm a b hab => simp [divDiff_far_comm R a b hab]
  | braid a b hab => simp [divDiff_neighbour_braid R a b hab]

/-- The operator `∂_w`: the product of the divided differences along the chosen reduced word
of `w`, so that the final letter of the word is applied first. -/
def divDiffOfPerm (v : Perm (Fin (n + 1))) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  ((Perm.reducedWord n v).map (divDiff R)).prod

/-- The free algebra on the nilHecke generators acting on polynomials: `xᵢ` is multiplication
by `Xᵢ`, and `∂ⱼ` is the corresponding divided difference. -/
def nilHeckeAction : FreeAlgebra R (Fin (n + 1) ⊕ Fin n) →ₐ[R]
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  FreeAlgebra.lift R (Sum.elim (fun k => LinearMap.mulLeft R (X k)) (divDiff R))

/-- The polynomial representation of the nilCoxeter algebra, sending the generator `Tᵢ` to the
divided difference `∂ᵢ`. -/
def nilCoxeterAction : NilCoxeterAlgebra R n →ₐ[R]
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (divDiff R), fun _ _ => nilCoxeterRel_divDiff R⟩

/-- The Schubert polynomial attached to `w`. With `w₀` the longest permutation, it is obtained by
applying `∂_{w⁻¹ w₀}` to the staircase monomial `X₀ⁿ X₁ⁿ⁻¹ ⋯ Xₙ₋₁`. -/
def schubertPolynomial (v : Perm (Fin (n + 1))) :
    MvPolynomial (Fin (n + 1)) R :=
  divDiffOfPerm R (v⁻¹ * Perm.longestElement n)
    (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))

/-- The divided difference regarded as a linear map over the symmetric polynomials. Linearity
holds because symmetric polynomials are fixed by `sᵢ`. -/
def divDiffSymmLinear (k : Fin n) :
    MvPolynomial (Fin (n + 1)) R →ₗ[symmetricSubalgebra (Fin (n + 1)) R]
      MvPolynomial (Fin (n + 1)) R where
  toFun := divDiff R k
  map_add' := map_add (divDiff R k)
  map_smul' c F := by
    have stable : rename (swap k.castSucc k.succ) c.1 = c.1 := c.2 _
    have expand : rename (swap k.castSucc k.succ) (c.1 * F) =
        c.1 * rename (swap k.castSucc k.succ) F := by
      rw [map_mul, stable]
    simp only [smul_eq_mul, Subalgebra.smul_def, RingHom.id_apply]
    have nz : (X k.castSucc - X k.succ : MvPolynomial (Fin (n + 1)) R) ≠ 0 :=
      sub_ne_zero.mpr <| (X_injective (R := R)).ne (Fin.castSucc_lt_succ (i := k)).ne
    refine mul_left_cancel₀ nz ?_
    linear_combination mul_divDiff_eq_sub_rename R k (c.1 * F) -
      c.1 * mul_divDiff_eq_sub_rename R k F - expand

variable {R}

/-- The basis of Schubert polynomials over the symmetric polynomials, built from the hypotheses of
linear independence and spanning. -/
def schubertBasis
    (indep : LinearIndependent (symmetricSubalgebra (Fin (n + 1)) R)
      (schubertPolynomial (n := n) R))
    (spans : ⊤ ≤ Submodule.span
      (symmetricSubalgebra (Fin (n + 1)) R) (Set.range (schubertPolynomial (n := n) R))) :
    Module.Basis (Perm (Fin (n + 1)))
      (symmetricSubalgebra (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R) :=
  Module.Basis.mk indep spans

variable (R)

/-- The nilHecke action in coordinates: a generator is sent to the matrix of its operator with
respect to the Schubert basis, whose entries are symmetric polynomials. -/
def nilHeckeMatrix
    (indep : LinearIndependent (symmetricSubalgebra (Fin (n + 1)) R)
      (schubertPolynomial (n := n) R))
    (spans : ⊤ ≤ Submodule.span
      (symmetricSubalgebra (Fin (n + 1)) R) (Set.range (schubertPolynomial (n := n) R))) :
    FreeAlgebra R (Fin (n + 1) ⊕ Fin n) →ₐ[R] Matrix (Perm (Fin (n + 1)))
      (Perm (Fin (n + 1))) (symmetricSubalgebra (Fin (n + 1)) R) :=
  let b := schubertBasis indep spans
  FreeAlgebra.lift R (Sum.elim
    (fun k => LinearMap.toMatrix b b (LinearMap.mulLeft
      (symmetricSubalgebra (Fin (n + 1)) R) (X k : MvPolynomial (Fin (n + 1)) R)))
    (fun k => LinearMap.toMatrix b b (divDiffSymmLinear R k)))

omit [IsDomain R]

/-- The degree `e` part of the matrices over the symmetric polynomials. Here each variable has
degree `2`, and the basis vector indexed by `w` sits in degree twice the length of `w`. -/
def schubertMatrixGradedPart (e : ℤ) :
    Submodule R (Matrix (Perm (Fin (n + 1))) (Perm (Fin (n + 1)))
      (symmetricSubalgebra (Fin (n + 1)) R)) :=
  ⨅ (u : Perm (Fin (n + 1))) (v : Perm (Fin (n + 1))),
    (weightedHomogeneousSubmodule R
        (fun _ : Fin (n + 1) => (2 : ℤ))
        (e + 2 * Perm.coxeterLength n v - 2 * Perm.coxeterLength n u)).comap
      ((Subalgebra.val _).toLinearMap ∘ₗ (LinearMap.proj v :
          ((Perm (Fin (n + 1))) → symmetricSubalgebra (Fin (n + 1)) R) →ₗ[R] _) ∘ₗ
        (LinearMap.proj u : Matrix (Perm (Fin (n + 1)))
          (Perm (Fin (n + 1))) (symmetricSubalgebra (Fin (n + 1)) R) →ₗ[R] _))

end MvPolynomial
