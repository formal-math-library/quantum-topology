import Canon.Published3.Cluster.BipartiteSeed.Sanity
import Canon.Published3.Cluster.PointedElement.Sanity
import Canon.Published3.Cluster.PointedFunction

/-!
# Tests for pointed rational functions
-/

namespace Published3.Cluster.PointedFunctionSanity

open MvPolynomial _root_.Cluster

variable (R : Type*) [CommRing R] {F : Type*} [Field F] [Algebra R F] {ι κ : Type*} [Fintype ι]
  {x : ι → F} {B : Matrix ι κ ℤ} {g : ι → ℤ} {f : F}

/-- The monomials in the variables of the seed are pointed at their exponents. -/
theorem isPointed_monomial : IsPointed R x B g (∏ i, x i ^ g i) :=
  ⟨1, map_one _, by simp⟩

/-- Products of pointed functions are pointed at the sum of the exponents. -/
theorem IsPointed.mul {g' : ι → ℤ} {f' : F} (hx : ∀ i, x i ≠ 0) (h : IsPointed R x B g f)
    (h' : IsPointed R x B g' f') : IsPointed R x B (g + g') (f * f') := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := h'
  refine ⟨P * Q, by rw [map_mul, hP, hQ, mul_one], ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib, map_mul]
  ring

/-- Without exchangeable variables only the monomials are pointed. -/
theorem isPointed_iff_of_isEmpty [IsEmpty κ] : IsPointed R x B g f ↔ f = ∏ i, x i ^ g i := by
  refine ⟨?_, fun h => h ▸ isPointed_monomial R⟩
  rintro ⟨P, hP, rfl⟩
  rw [eq_C_of_isEmpty P, ← constantCoeff_eq, hP]
  simp

private theorem prod_zpow_eq_zpow_sum {a : F} (ha : a ≠ 0) [Fintype κ] (e : κ → ℤ) :
    a ^ ∑ j, e j = ∏ j, a ^ e j := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ ha, ih]

/-- The pointed functions as sums of Laurent monomials. -/
theorem isPointed_iff_exists_sum [Fintype κ] (hx : ∀ i, x i ≠ 0) : IsPointed R x B g f ↔
    ∃ P : MvPolynomial κ R, P.coeff 0 = 1 ∧ f = ∑ n ∈ P.support,
      P.coeff n • ∏ i, x i ^ (g i + ∑ j, B i j * n j) := by
  refine exists_congr fun P => and_congr Iff.rfl (Eq.congr_right ?_)
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : ∏ j, yHat x B j ^ n j = ∏ i, x i ^ ∑ j, B i j * n j := by
    simp only [yHat, ← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_zpow_eq_zpow_sum (hx i)]
    exact Finset.prod_congr rfl fun j _ => by rw [zpow_mul, zpow_natCast]
  simp only [zpow_add₀ (hx _), Finset.prod_mul_distrib, h, Algebra.smul_def]
  ring

/-- The new variable of the seed mutated at `k` is pointed at the exponent `-e_k + [-b_k]_+`. -/
theorem isPointed_mutationAt {m : ℕ} {ex : Finset (Fin m)} {x : Fin m → F} (hx : ∀ i, x i ≠ 0)
    (B : Matrix (Fin m) ex ℤ) (k : ex) : IsPointed R x B
      (fun i => max (-B i k) 0 - if i = k then 1 else 0)
      ((SkewSymmetrizableSeed.mutationAt k x B).1 k) := by
  refine ⟨1 + X k, by simp, mul_left_cancel₀ (hx k) ((exchange_yHat x hx B k).trans ?_)⟩
  have h : ∏ i, x i ^ (if i = k then 1 else 0 : ℤ) = x k := by simp
  simp only [zpow_sub₀ (hx _), Finset.prod_div_distrib, h, map_add, map_one, aeval_X,
    ← Int.ofNat_toNat, zpow_natCast]
  rw [← mul_assoc, mul_div_cancel₀ _ (hx k), mul_comm]

/-- The quantum seeds with the parameter `1`. The pointed elements are the pointed functions. -/
theorem isPointedAt_iff {k : Type*} [CommRing k] {F : Type*} [Field F] [Algebra k F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ex : Finset ι} (S : QuantumSeed (1 : kˣ) F ex) (g : ι → ℤ)
    (f : F) :
    QuantumSeed.IsPointedAt S g f ↔ IsPointed k (fun i => S.M (Pi.single i 1)) S.B g f := by
  let M : Multiplicative (ι → ℤ) →* F :=
    { toFun := fun a => S.M a.toAdd
      map_one' := S.M_zero
      map_mul' := fun a b => by simp [S.M_mul_M] }
  have h (a : ι → ℤ) : ∏ i, S.M (Pi.single i 1) ^ a i = S.M a := by
    refine (Finset.prod_congr rfl fun i _ => (map_zpow M (.ofAdd (Pi.single i 1)) (a i)).symm).trans
      ((map_prod M _ _).symm.trans (congrArg S.M ?_))
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine exists_congr fun P => and_congr Iff.rfl (Eq.congr_right ?_)
  rw [QuantumSeed.PointedTest.expansion_eq_aeval, h]
  congr 3
  exact funext fun j => (h _).symm

end Published3.Cluster.PointedFunctionSanity
