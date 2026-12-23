import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Models.Published5.ClusterScattering.TruncatedTorus
import Canon.Published5.ClusterScattering.TruncatedTorus
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Tests for the truncated quantum torus of an exchange matrix

The truncated quantum torus has the basis of the monomials of degree at most `N`.  The exponents of
`q` in their products are those of the monomials of the library's quantum scattering diagrams.  To
the order `0` only the scalars are left, for `q = 1` one finds the truncated polynomials, and in
type `A₂` the variables satisfy `X₁ * X₂ = q² • X₂ * X₁`.
-/

namespace Published5.Scattering.TruncatedTorusSanity

open Cluster

variable {ι : Type*} {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] {q : kˣ} {N : ℕ}

/-- The value of the form of the exchange matrix. -/
theorem exchangeForm_apply (a b : ex → ℤ) :
    exchangeForm B a b = ∑ i : ex, (∑ j : ex, B i j * a j) * b i :=
  rfl

/-- The form of the exchange matrix has the values `{e j, e i} = B i j`. -/
theorem exchangeForm_single [DecidableEq ι] (i j : ex) :
    exchangeForm B (Pi.single j 1) (Pi.single i 1) = B i j := by
  simp [exchangeForm_apply, Pi.single_apply]

/-- The exponent of `q` in the product of `X ^ a` and `X ^ b` is the height of the exponent `p*(a)`
with respect to `b`. -/
theorem exchangeForm_eq_wallHeight [Fintype ι] (a b : ex →₀ ℕ) :
    exchangeForm B (fun j => a j) (fun j => b j) = wallHeight b (wallExponent B a) := by
  rw [wallHeight, dotProduct_wallNormal_eq]
  rfl

/-- The truncated quantum torus has the basis of the monomials `X ^ n` of degree at most `N`, they
multiply by the rule of the quantum torus, and the monomials of greater degree vanish. -/
theorem exists_basis (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) :
    ∃ (X : (ex →₀ ℕ) → TruncatedTorus B q N)
      (b : Module.Basis {n : ex →₀ ℕ // n.degree ≤ N} k (TruncatedTorus B q N)),
      (∀ n, b n = X n) ∧ (∀ n, N < n.degree → X n = 0) ∧ X 0 = 1 ∧ ∀ a b, X a * X b =
        ((q ^ exchangeForm B (fun j => a j) (fun j => b j) : kˣ) : k) • X (a + b) :=
  ⟨TruncatedTorus.monomial B q N, TruncatedTorus.basis B q N, TruncatedTorus.basis_apply,
    fun _ => TruncatedTorus.monomial_eq_zero, TruncatedTorus.monomial_zero,
    TruncatedTorus.monomial_mul⟩

/-- The truncated quantum torus of every order `N` is different from the zero ring. -/
theorem nontrivial [Nontrivial k] (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) :
    Nontrivial (TruncatedTorus B q N) :=
  ⟨_, _, (TruncatedTorus.basis B q N).ne_zero ⟨0, by simp⟩⟩

/-- To the order `0` only the scalars are left. -/
theorem bijective_algebraMap (B : Matrix ι ex ℤ) (q : kˣ) :
    Function.Bijective (algebraMap k (TruncatedTorus B q 0)) := by
  let o : {n : ex →₀ ℕ // n.degree ≤ 0} := ⟨0, by simp⟩
  have _ : Subsingleton {n : ex →₀ ℕ // n.degree ≤ 0} := ⟨fun n n' => Subtype.ext
    (((Finsupp.degree_eq_zero_iff _).1 (Nat.le_zero.1 n.2)).trans
      ((Finsupp.degree_eq_zero_iff _).1 (Nat.le_zero.1 n'.2)).symm)⟩
  let e := (TruncatedTorus.basis B q 0).repr ≪≫ₗ Finsupp.uniqueLinearEquiv k k o
  have he : e ∘ algebraMap k (TruncatedTorus B q 0) = id := by
    funext r
    have h1 : (1 : TruncatedTorus B q 0) = TruncatedTorus.basis B q 0 o := by
      rw [TruncatedTorus.basis_apply]
      exact TruncatedTorus.monomial_zero.symm
    simp [e, Algebra.algebraMap_eq_smul_one, h1]
  exact (e.bijective.of_comp_iff' _).1 (he ▸ Function.bijective_id)

/-- Lowering the order gives the quotient maps of an inverse system. -/
theorem exists_algHom_succ (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) :
    ∃ f : TruncatedTorus B q (N + 1) →ₐ[k] TruncatedTorus B q N, Function.Surjective f ∧
      ∀ n, f (TruncatedTorus.monomial B q (N + 1) n) = TruncatedTorus.monomial B q N n := by
  have hf := TruncatedTorus.lift_monomial (N := N + 1) (TruncatedTorus.monomial B q N)
    TruncatedTorus.monomial_mul TruncatedTorus.monomial_zero
    fun n hn => TruncatedTorus.monomial_eq_zero (N.lt_succ_self.trans hn)
  refine ⟨_, fun y => ?_, hf⟩
  have hy : y ∈ Submodule.span k (Set.range fun n : {n : ex →₀ ℕ // n.degree ≤ N} =>
      TruncatedTorus.monomial B q N n) := by
    rw [TruncatedTorus.span_monomial]
    exact Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.range (AlgHom.toLinearMap _))).2 ?_ hy
  rintro _ ⟨n, rfl⟩
  exact ⟨_, hf n⟩

/-- For `q = 1` the truncated quantum torus is the ring of polynomials modulo the monomials of
degree greater than `N`. -/
theorem nonempty_algEquiv_one (B : Matrix ι ex ℤ) (N : ℕ) :
    Nonempty (TruncatedTorus B (1 : kˣ) N ≃ₐ[k] MvPolynomial ex k ⧸
      Ideal.span ((fun n => MvPolynomial.monomial n (1 : k)) '' {n | N < n.degree})) := by
  set I := Ideal.span ((fun n => MvPolynomial.monomial n (1 : k)) '' {n : ex →₀ ℕ | N < n.degree})
    with hI
  let X := TruncatedTorus.monomial B (1 : kˣ) N
  let Y : (ex →₀ ℕ) → MvPolynomial ex k ⧸ I := fun n =>
    Ideal.Quotient.mkₐ k I (MvPolynomial.monomial n 1)
  let f : TruncatedTorus B (1 : kˣ) N →ₐ[k] MvPolynomial ex k ⧸ I := TruncatedTorus.lift Y
    (fun a b => by
      rw [one_zpow, Units.val_one, one_smul, ← map_mul, MvPolynomial.monomial_mul, one_mul])
    (map_one (Ideal.Quotient.mkₐ k I))
    fun n hn => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨n, hn, rfl⟩)
  have hf : ∀ n, f (X n) = Y n := TruncatedTorus.lift_monomial _ _ _ _
  -- the linear maps between polynomials and the truncated torus
  let s : TruncatedTorus B (1 : kˣ) N →ₗ[k] MvPolynomial ex k :=
    (TruncatedTorus.basis B 1 N).constr k fun n => MvPolynomial.monomial (n : ex →₀ ℕ) 1
  let g : MvPolynomial ex k →ₗ[k] TruncatedTorus B (1 : kˣ) N :=
    (MvPolynomial.basisMonomials ex k).constr k X
  have hs : ∀ n : {n : ex →₀ ℕ // n.degree ≤ N}, s (X n) = MvPolynomial.monomial (n : ex →₀ ℕ) 1 :=
    fun n => by
      have h := (TruncatedTorus.basis B (1 : kˣ) N).constr_basis k
        (fun n => (MvPolynomial.monomial (n : ex →₀ ℕ) 1 : MvPolynomial ex k)) n
      rwa [TruncatedTorus.basis_apply] at h
  have hg : ∀ n, g (MvPolynomial.monomial n 1) = X n := fun n => by
    have h := (MvPolynomial.basisMonomials ex k).constr_basis k X n
    rwa [MvPolynomial.coe_basisMonomials] at h
  have hgs : g ∘ₗ s = LinearMap.id := (TruncatedTorus.basis B 1 N).ext fun n => by
    rw [TruncatedTorus.basis_apply, LinearMap.comp_apply, hs, hg]
    rfl
  have hms : (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ s = f.toLinearMap :=
    (TruncatedTorus.basis B 1 N).ext fun n => by
      rw [TruncatedTorus.basis_apply, LinearMap.comp_apply, hs]
      exact (hf n).symm
  have hfg : f.toLinearMap ∘ₗ g = (Ideal.Quotient.mkₐ k I).toLinearMap :=
    (MvPolynomial.basisMonomials ex k).ext fun n => by
      rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, hg]
      exact hf n
  have hgI : ∀ p ∈ I, g p = 0 := by
    intro p hp
    rw [hI, MvPolynomial.mem_ideal_span_monomial_image] at hp
    rw [p.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨i, hi, him⟩ := hp m hm
    have h1 : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have h2 : N < m.degree := lt_of_lt_of_le hi (Finsupp.degree_mono him)
    rw [h1, map_smul, hg, show X m = 0 from TruncatedTorus.monomial_eq_zero h2, smul_zero]
  refine ⟨AlgEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩⟩
  · have h1 : s x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun hms x).trans hx)
    exact (DFunLike.congr_fun hgs x).symm.trans (hgI _ h1)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    exact ⟨g p, DFunLike.congr_fun hfg p⟩

/-- The monomial of exponent `∑ r, a r • e (i r)` is the ordered product of the powers
`X (i r) ^ a r` times `q` to the power `-∑ r < s, a r * a s * {e (i r), e (i s)}`. -/
theorem monomial_sum_single (hB : ∀ i j : ex, B i j = -B j i) {n : ℕ} (i : Fin n → ex)
    (a : Fin n → ℕ) : TruncatedTorus.monomial B q N (∑ r, Finsupp.single (i r) (a r)) =
      ((q ^ (-∑ r, ∑ s, if r < s then a r * a s * B (i s) (i r) else 0) : kˣ) : k) •
        (List.ofFn fun r => TruncatedTorus.monomial B q N (Finsupp.single (i r) 1) ^ a r).prod := by
  classical
  have hform (i j : ex) (a b : ℕ) :
      monomialForm B (Finsupp.single i a) (Finsupp.single j b) = a * b * B j i := by
    rw [monomialForm, exchangeForm_apply]
    simp [Finsupp.single_apply]
    ring
  have hpow (i : ex) (a : ℕ) : TruncatedTorus.monomial B q N (Finsupp.single i 1) ^ a =
      TruncatedTorus.monomial B q N (Finsupp.single i a) := by
    induction a with
    | zero => rw [pow_zero, Finsupp.single_zero, TruncatedTorus.monomial_zero]
    | succ a ih =>
      have h0 : B i i = 0 := by linarith [hB i i]
      rw [pow_succ, ih, TruncatedTorus.monomial_mul, hform, h0, mul_zero, zpow_zero, Units.val_one,
        one_smul, Finsupp.single_add]
  have hsum (j : ex) (b : ℕ) {n : ℕ} (i : Fin n → ex) (a : Fin n → ℕ) :
      monomialForm B (Finsupp.single j b) (∑ r, Finsupp.single (i r) (a r)) =
        ∑ r, b * a r * B (i r) j := by
    have h0 : monomialForm B (Finsupp.single j b) 0 = 0 := by
      have h := monomialForm_add_right (B := B) (Finsupp.single j b) 0 0
      rw [add_zero] at h
      omega
    let φ : (ex →₀ ℕ) →+ ℤ := ⟨⟨monomialForm B (Finsupp.single j b), h0⟩, monomialForm_add_right _⟩
    exact (map_sum φ _ _).trans (Finset.sum_congr rfl fun r _ => hform j (i r) b (a r))
  induction n with
  | zero => simp [TruncatedTorus.monomial_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hpow]
    have h := ih (fun r => i r.succ) fun r => a r.succ
    have h1 := TruncatedTorus.monomial_mul (B := B) (q := q) (N := N) (Finsupp.single (i 0) (a 0))
      (∑ r : Fin n, Finsupp.single (i r.succ) (a r.succ))
    rw [hsum] at h1
    rw [h, mul_smul_comm] at h1
    simp only [Fin.sum_univ_succ, if_false, zero_add, Fin.succ_pos, if_true, Fin.not_lt_zero,
      Fin.succ_lt_succ_iff]
    rw [neg_add, zpow_add, Units.val_mul, mul_smul, h1, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- Fixing the monomials and inverting `q` is an isomorphism with the opposite ring: the
antiautomorphism of the quantum torus. -/
theorem exists_algHom_op (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ) (N : ℕ) :
    ∃ f : TruncatedTorus B q N →ₐ[k] (TruncatedTorus B q⁻¹ N)ᵐᵒᵖ, Function.Bijective f ∧
      ∀ n, f (TruncatedTorus.monomial B q N n) =
        MulOpposite.op (TruncatedTorus.monomial B q⁻¹ N n) := by
  have hform (a b : ex →₀ ℕ) : monomialForm B b a = -monomialForm B a b := by
    rw [monomialForm, monomialForm, exchangeForm_apply, exchangeForm_apply]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB i j]
    ring
  obtain ⟨f, hf⟩ : ∃ f : TruncatedTorus B q N →ₐ[k] (TruncatedTorus B q⁻¹ N)ᵐᵒᵖ,
      ∀ n, f (TruncatedTorus.monomial B q N n) =
        MulOpposite.op (TruncatedTorus.monomial B q⁻¹ N n) :=
    ⟨_, TruncatedTorus.lift_monomial _ (fun a b => by
      rw [← MulOpposite.op_mul, TruncatedTorus.monomial_mul, hform, inv_zpow', neg_neg,
        MulOpposite.op_smul, add_comm])
      (by rw [TruncatedTorus.monomial_zero, MulOpposite.op_one])
      fun n hn => by rw [TruncatedTorus.monomial_eq_zero hn, MulOpposite.op_zero]⟩
  let e := (TruncatedTorus.basis B q N).equiv
    ((TruncatedTorus.basis B q⁻¹ N).map (MulOpposite.opLinearEquiv k)) (Equiv.refl _)
  have he : f.toLinearMap = e.toLinearMap := (TruncatedTorus.basis B q N).ext fun n => by
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.map_apply, Equiv.refl_apply,
      TruncatedTorus.basis_apply, TruncatedTorus.basis_apply]
    exact hf n
  exact ⟨f, (congrArg DFunLike.coe he : ⇑f = ⇑e) ▸ e.bijective, hf⟩

section TypeA2

open WallSanity

/-- The variable `X i` of the truncated quantum torus of type `A₂` over the rationals. -/
noncomputable def a2X (q : ℚˣ) (N : ℕ) (i : Fin 2) : TruncatedTorus a2B q N :=
  TruncatedTorus.monomial a2B q N (a2e i)

/-- The products of the two variables of type `A₂`. -/
theorem a2X_mul (q : ℚˣ) (N : ℕ) :
    a2X q N 0 * a2X q N 1 = (q : ℚ) • TruncatedTorus.monomial a2B q N (a2e 0 + a2e 1) ∧
      a2X q N 1 * a2X q N 0 =
        ((q⁻¹ : ℚˣ) : ℚ) • TruncatedTorus.monomial a2B q N (a2e 0 + a2e 1) := by
  have h : ∀ i : Fin 2, (fun j => (a2e i j : ℤ)) = Pi.single ⟨i, Finset.mem_univ i⟩ 1 := by
    intro i
    funext j
    simp [a2e, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h01 : monomialForm a2B (a2e 0) (a2e 1) = 1 := by
    rw [monomialForm, h, h, exchangeForm_single]
    rfl
  have h10 : monomialForm a2B (a2e 1) (a2e 0) = -1 := by
    rw [monomialForm, h, h, exchangeForm_single]
    rfl
  constructor
  · rw [a2X, a2X, TruncatedTorus.monomial_mul, h01, zpow_one]
  · rw [a2X, a2X, TruncatedTorus.monomial_mul, h10, zpow_neg_one, add_comm]

/-- The variables of type `A₂` satisfy `X₁ * X₂ = q² • X₂ * X₁`. -/
theorem a2X_comm (q : ℚˣ) (N : ℕ) :
    a2X q N 0 * a2X q N 1 = (q : ℚ) ^ 2 • (a2X q N 1 * a2X q N 0) := by
  rw [(a2X_mul q N).1, (a2X_mul q N).2, smul_smul, sq, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- The product `X₁ * X₂` of type `A₂` has degree `2`: it vanishes to the order `1`, and not to the
order `2`. -/
theorem a2X_mul_eq_zero (q : ℚˣ) : a2X q 1 0 * a2X q 1 1 = 0 ∧ a2X q 2 0 * a2X q 2 1 ≠ 0 := by
  have hdeg : (a2e 0 + a2e 1).degree = 2 := by simp [a2e]
  constructor
  · rw [(a2X_mul q 1).1, TruncatedTorus.monomial_eq_zero (by omega), smul_zero]
  · rw [(a2X_mul q 2).1, smul_ne_zero_iff]
    exact ⟨q.ne_zero, TruncatedTorus.basis_apply (B := a2B) (q := q) ⟨_, hdeg.le⟩ ▸
      (TruncatedTorus.basis a2B q 2).ne_zero _⟩

end TypeA2

end Published5.Scattering.TruncatedTorusSanity
