/-
Values and properties of the localization formula.
-/
import Canon.Published3.AlgebraicTopology.FixedPointFormula
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot

/-!
# The fixed point formula: values and properties

On the projective space of dimension `n` the hyperplane class `h` has `∫ h ^ n = 1`, and the lower
powers have the integral zero.  The integral of the Euler class is the number of the fixed points.
The sum is linear, and for the affine line, which is not closed, it is not a polynomial.
-/

namespace Published3.FixedPointFormulaSanity

open MvPolynomial

variable {P : Type*} [Fintype P]

section ProjectiveSpace

variable (k : Type*) [Field k] (n : ℕ)

/-- The relation `∏ (h + X i) = 0` of the hyperplane class `h` on the projective space, for the
weights `X i` of the torus at the coordinate lines. -/
noncomputable def relation : Polynomial (MvPolynomial (Fin (n + 1)) k) :=
  ∏ i, (Polynomial.X + Polynomial.C (X i))

/-- The restriction of the equivariant cohomology of the projective space to the coordinate line
number `p`, on which the hyperplane class has the weight `-X p`. -/
noncomputable def restriction (p : Fin (n + 1)) :
    AdjoinRoot (relation k n) →ₐ[MvPolynomial (Fin (n + 1)) k] MvPolynomial (Fin (n + 1)) k :=
  AdjoinRoot.liftAlgHom (relation k n) (Algebra.ofId _ _) (-X p) (by
    rw [relation, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [Algebra.ofId]))

/-- The weights of the torus on the tangent space of the projective space at the coordinate line
number `p`. -/
noncomputable def weights (p : Fin (n + 1)) : Multiset (MvPolynomial (Fin (n + 1)) k) :=
  (Finset.univ.erase p).val.map fun j => X j - X p

variable {k n}

/-- Value. On the projective space the power `h ^ m` of the hyperplane class has the integral one
for `m = n` and zero for `m < n`. -/
theorem fixedPointSum_projectiveSpace {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin (n + 1)) k) K] [IsFractionRing (MvPolynomial (Fin (n + 1)) k) K]
    {m : ℕ} (hm : m ≤ n) :
    fixedPointSum K (restriction k n) (weights k n) (AdjoinRoot.root (relation k n) ^ m) =
      if m = n then 1 else 0 := by
  let v (i : Fin (n + 1)) : K := algebraMap (MvPolynomial (Fin (n + 1)) k) K (-X i)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := fun i _ j _ h =>
    X_injective (R := k) (neg_injective (IsFractionRing.injective _ K h))
  have h := Lagrange.coeff_eq_sum hv (P := Polynomial.X ^ m) (by
    rw [Polynomial.degree_X_pow, Finset.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hm)
  rw [Finset.card_fin, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at h
  simp only [eq_comm (a := n)] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : restriction k n p (AdjoinRoot.root (relation k n)) = -X p :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have h2 : (weights k n p).prod = ∏ j ∈ Finset.univ.erase p, (X j - X p) := rfl
  simp only [map_pow, h1, h2, v, map_prod, Polynomial.eval_pow, Polynomial.eval_X, ← map_sub,
    neg_sub_neg]

end ProjectiveSpace

section Properties

variable {K S R : Type*} [Field K] [CommRing S] [CommRing R] [Algebra S R] [Algebra S K]
  {i : P → R →ₐ[S] S} {w : P → Multiset S}

/-- Value. The integral of the Euler class of the tangent bundle is the number of fixed points. -/
theorem fixedPointSum_euler {η : R} (hη : ∀ p, i p η = (w p).prod)
    (hw : ∀ p, algebraMap S K (w p).prod ≠ 0) : fixedPointSum K i w η = Fintype.card P := by
  simp [fixedPointSum, hη, div_self (hw _)]

/-- Property. The integral is additive. -/
theorem fixedPointSum_add (η θ : R) :
    fixedPointSum K i w (η + θ) = fixedPointSum K i w η + fixedPointSum K i w θ := by
  simp [fixedPointSum, add_div, Finset.sum_add_distrib]

/-- Property. The integral is linear over the equivariant cohomology of a point. -/
theorem fixedPointSum_smul (s : S) (η : R) :
    fixedPointSum K i w (s • η) = algebraMap S K s * fixedPointSum K i w η := by
  simp [fixedPointSum, mul_div_assoc, Finset.mul_sum]

end Properties

variable {σ k R : Type*} [Field k] [CommRing R] [Algebra (MvPolynomial σ k) R]

/-- Property. The integral of the ordinary class is the constant coefficient of the equivariant
integral. -/
theorem fixedPointIntegral_eq {i : P → R →ₐ[MvPolynomial σ k] MvPolynomial σ k}
    {w : P → Multiset (MvPolynomial σ k)} {η : R} {F : MvPolynomial σ k}
    (hF : algebraMap _ (FractionRing (MvPolynomial σ k)) F = fixedPointSum _ i w η)
    (h : ∃ F : MvPolynomial σ k,
      algebraMap _ (FractionRing (MvPolynomial σ k)) F = fixedPointSum _ i w η) :
    fixedPointIntegral i w η h = constantCoeff F :=
  congrArg constantCoeff (IsFractionRing.injective _ (FractionRing (MvPolynomial σ k))
    (h.choose_spec.trans hF.symm))

/-- Value. The top power of the hyperplane class has the integral one over the projective space, and
the lower powers have the integral zero. -/
theorem fixedPointIntegral_projectiveSpace {m n : ℕ} (hm : m ≤ n) :
    ∃ h, fixedPointIntegral (restriction k n) (weights k n)
      (AdjoinRoot.root (relation k n) ^ m) h = if m = n then 1 else 0 := by
  have h : algebraMap (MvPolynomial (Fin (n + 1)) k) (FractionRing (MvPolynomial (Fin (n + 1)) k))
      (if m = n then 1 else 0) =
        fixedPointSum _ (restriction k n) (weights k n) (AdjoinRoot.root (relation k n) ^ m) := by
    rw [fixedPointSum_projectiveSpace hm]
    split_ifs <;> simp
  refine ⟨⟨_, h⟩, (fixedPointIntegral_eq h _).trans ?_⟩
  split_ifs <;> simp

/-- Value. The affine line has one fixed point and is not closed: the sum for the class `1` is
`1 / X`, which is not a polynomial. -/
theorem not_exists_eq_fixedPointSum_line :
    ¬ ∃ F : MvPolynomial Unit k, algebraMap _ (FractionRing (MvPolynomial Unit k)) F =
      fixedPointSum _ (fun _ : Unit => AlgHom.id (MvPolynomial Unit k) _) (fun _ => {X ()}) 1 := by
  rintro ⟨F, hF⟩
  have hX : algebraMap _ (FractionRing (MvPolynomial Unit k)) (X ()) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial Unit k) _)).2 (X_ne_zero _)
  rw [fixedPointSum, Fintype.sum_unique, map_one, Multiset.prod_singleton, map_one,
    eq_div_iff hX, ← map_mul, ← map_one (algebraMap (MvPolynomial Unit k) _)] at hF
  have h := congrArg constantCoeff (IsFractionRing.injective _ _ hF)
  simp at h

end Published3.FixedPointFormulaSanity
